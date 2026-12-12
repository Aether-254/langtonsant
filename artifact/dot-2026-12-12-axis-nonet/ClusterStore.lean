import ClusterMachine
import OctetStore

/-!
# Wider active frame, with a guard on previously touched cells

As in the six-launch argument a disjoint partition is maintained only
in the eastern half-plane. The 32-column encodings below require
no bound on the coordinates of the passive pieces. The stronger guard
also stays disjoint from those pieces after a read, even when that
read changes black back to white.
-/

namespace LangtonsAnt.FreshPieces.Cluster

def ink (X Y : Int) (g : Nat) (r : Point) : Prop :=
  let q := rel X Y r
  0 ≤ q.1 ∧ q.1 < 32 ∧ -16 ≤ q.2 ∧ q.2 ≤ 17 ∧
    g.testBit (32*(q.2+16).toNat+q.1.toNat) = true

inductive Stash (R : Plan) (X parity : Int) : Nat → Ink → Prop
  | nil : Stash R X parity 0 (fun _ => False)
  | cons {k n : Nat} {g : Nat} {Y : Int} {P : Ink}
      (hk : 0 < k) (hg : Stored R k g) (hy : (X+Y+1)%2 = parity)
      (hd : ∀ r, ink X Y g r → ¬ P r) (ht : Stash R X parity n P) :
      Stash R X parity (k+n) (fun r => ink X Y g r ∨ P r)

variable {R : Plan} {n k c : Nat} {X Y parity : Int} {P : Ink} {p : Point}

theorem Stash.take (h : Stash R X parity n P) (hp : P p) :
    ∃ (k m : Nat) (g : Nat) (Y : Int) (Q : Ink),
      0 < k ∧ k+m=n ∧ Stored R k g ∧ (X+Y+1)%2=parity ∧ ink X Y g p ∧
      (∀ r, P r ↔ ink X Y g r ∨ Q r) ∧
      (∀ r, ink X Y g r → ¬ Q r) ∧ Stash R X parity m Q := by
  induction h with
  | nil => contradiction
  | @cons k n g Y P hk hg hy hd ht ih =>
    rcases hp with hp|hp
    · exact ⟨k,n,g,Y,P,hk,rfl,hg,hy,hp,fun _ => Iff.rfl,hd,ht⟩
    · obtain ⟨j,m,b,Z,Q,hj,hm,hb,hz,hp,hq,hdis,ht'⟩ := ih hp
      refine ⟨j,k+m,b,Z,fun r => ink X Y g r ∨ Q r,hj,by omega,hb,hz,hp,?_,?_,
        .cons hk hg hy ?_ ht'⟩
      · intro r
        dsimp only
        rw [hq r]
        exact or_left_comm
      · intro r hr h
        rcases h with h|h
        · exact hd r h ((hq r).mpr (.inl hr))
        · exact hdis r hr h
      · intro r hr hr'
        exact hd r hr ((hq r).mpr (.inr hr'))

theorem live_place (X Y Z : Int) (g : Nat) (r : Point) (h : -24 ≤ Z-Y) :
    Octet.live X Y (place g (Z-Y)) r ↔ ink X Z g r := by
  simp only [Octet.live,Octet.Frame,ink,rel,place,Octet.cell,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hx',hy⟩,hl,hu,hbit⟩
    refine ⟨hx,hx',by omega,by omega,?_⟩
    have he : 32*(r.2-Y+40).toNat+(r.1-X).toNat-32*(24+(Z-Y)).toNat =
        32*(r.2-Z+16).toNat+(r.1-X).toNat := by omega
    rwa [he] at hbit
  · rintro ⟨hx,hx',hl,hu,hbit⟩
    refine ⟨⟨hx,hx',by omega⟩,by omega,by omega,?_⟩
    have he : 32*(r.2-Y+40).toNat+(r.1-X).toNat-32*(24+(Z-Y)).toNat =
        32*(r.2-Z+16).toNat+(r.1-X).toNat := by omega
    rwa [he]

structure Linked (R : Plan) (X Y parity : Int) (n : Nat) (s : State) (b : Nat) (P : Ink) : Prop where
  stash : Stash R X parity n P
  disj : ∀ r, Octet.live X Y b r → ¬ P r
  board : ∀ r, X ≤ r.1 → (s.board r = true ↔ Octet.live X Y b r ∨ P r)

variable {s : State} {b : Nat}

theorem Linked.read (a : Linked R X Y parity n s b P)
    (hf : Octet.Frame (rel X Y s.pos)) (hp : ¬ P s.pos) :
    s.board s.pos = b.testBit (Octet.cell (rel X Y s.pos)) := by
  have hx : X ≤ s.pos.1 := by simp only [Octet.Frame,rel] at hf; omega
  have h := a.board _ hx
  simp only [Octet.live,hf,true_and,hp,or_false] at h
  exact Bool.eq_iff_iff.mpr h

theorem Linked.step (a : Linked R X Y parity n s b P) (hf : Octet.Frame (rel X Y s.pos))
    (hp : ¬ P s.pos) :
    Linked R X Y parity n (LangtonsAnt.step s) (b ^^^ 2^Octet.cell (rel X Y s.pos)) P := by
  refine ⟨a.stash, ?_, ?_⟩
  · intro r hr
    rw [Octet.live_xor hf] at hr
    split at hr
    · subst r; exact hp
    · exact a.disj r hr
  · intro r hr
    change flip s.board s.pos r = true ↔ _
    rw [Octet.live_xor hf]
    by_cases he : r=s.pos
    · subst r
      have h := a.board _ hr
      simp only [hp,or_false] at h
      simp [flip_same,hp,←h]
    · rw [ite_eq_right he,flip_other _ he]
      exact a.board r hr

theorem Linked.merge {Z : Int} {g m : Nat} {Q : Ink}
    (a : Linked R X Y parity n s b P) (hz : -24 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r)
    (hd : ∀ r, ink X Z g r → ¬ Q r) (ht : Stash R X parity m Q) :
    Linked R X Y parity m s (place g (Z-Y) ||| b) Q := by
  refine ⟨ht,?_,?_⟩
  · intro r hr
    rw [Octet.live_or,live_place X Y Z g r hz] at hr
    rcases hr with hr|hr
    · exact hd _ hr
    · exact fun h => a.disj _ hr ((hq r).mpr (.inr h))
  · intro r hr
    rw [a.board _ hr,hq,Octet.live_or,live_place X Y Z g r hz,or_assoc]
    exact or_left_comm


variable {u : Nat}

theorem split_guard {g : Nat} {Z : Int} {Q : Ink}
    (h : Octet.Clear X Y u P) (a : Linked R X Y parity n s b P) (hz : -24 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r) :
    place g (Z-Y) &&& (b ||| u) = 0 ∧ Octet.Clear X Y u Q := by
  constructor
  · refine Octet.disj_zero X Y ?_
    intro r hr hr'
    have hp := (hq r).mpr (.inl ((live_place X Y Z g r hz).mp hr))
    rcases (Octet.live_or X Y b u r).mp hr' with hl|hl
    · exact a.disj r hl hp
    · exact h r hl hp
  · intro r hr hr'
    exact h _ hr ((hq r).mpr (.inr hr'))

#print axioms Stash.take
#print axioms Linked.step
#print axioms split_guard

end LangtonsAnt.FreshPieces.Cluster

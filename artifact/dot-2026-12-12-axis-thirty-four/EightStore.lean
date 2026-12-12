import EightMachine
import FreshStash

/-!
# Wider active frame, with a guard on previously touched cells

As in the six-launch argument a disjoint partition is maintained only
in the eastern half-plane. The sixteen-column encodings below require
no bound on the coordinates of the passive pieces. The stronger guard
also stays disjoint from those pieces after a read, even when that
read changes black back to white.
-/

namespace LangtonsAnt.FreshPieces.Eight

def ink (X Y : Int) (g : Nat) (r : Point) : Prop :=
  let q := rel X Y r
  0 ≤ q.1 ∧ q.1 < 16 ∧ -10 ≤ q.2 ∧ q.2 ≤ 9 ∧
    g.testBit (16*(q.2+10).toNat+q.1.toNat) = true

def Frame (q : Point) : Prop := 0 ≤ q.1 ∧ q.1 < 16 ∧ -64 ≤ q.2

def live (X Y : Int) (b : Nat) (r : Point) : Prop :=
  Frame (rel X Y r) ∧ b.testBit (cell (rel X Y r)) = true

inductive Stash (lib : Pool) (X parity : Int) : Nat → Ink → Prop
  | nil : Stash lib X parity 0 (fun _ => False)
  | cons {k n : Nat} {g : Nat} {Y : Int} {P : Ink}
      (hk : 0 < k) (hg : g ∈ lib k) (hy : (X+Y+1)%2 = parity)
      (hd : ∀ r, ink X Y g r → ¬ P r) (ht : Stash lib X parity n P) :
      Stash lib X parity (k+n) (fun r => ink X Y g r ∨ P r)

variable {lib : Pool} {n k c : Nat} {X Y parity : Int} {P : Ink} {p : Point}

theorem Stash.take (h : Stash lib X parity n P) (hp : P p) :
    ∃ (k m : Nat) (g : Nat) (Y : Int) (Q : Ink),
      0 < k ∧ k+m=n ∧ g ∈ lib k ∧ (X+Y+1)%2=parity ∧ ink X Y g p ∧
      (∀ r, P r ↔ ink X Y g r ∨ Q r) ∧
      (∀ r, ink X Y g r → ¬ Q r) ∧ Stash lib X parity m Q := by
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

theorem live_place (X Y Z : Int) (g : Nat) (r : Point) (h : -54 ≤ Z-Y) :
    live X Y (place g (Z-Y)) r ↔ ink X Z g r := by
  simp only [live,Frame,ink,rel,place,cell,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hx',hy⟩,hl,hu,hbit⟩
    refine ⟨hx,hx',by omega,by omega,?_⟩
    have he : 16*(r.2-Y+64).toNat+(r.1-X).toNat-16*(54+(Z-Y)).toNat =
        16*(r.2-Z+10).toNat+(r.1-X).toNat := by omega
    rwa [he] at hbit
  · rintro ⟨hx,hx',hl,hu,hbit⟩
    refine ⟨⟨hx,hx',by omega⟩,by omega,by omega,?_⟩
    have he : 16*(r.2-Y+64).toNat+(r.1-X).toNat-16*(54+(Z-Y)).toNat =
        16*(r.2-Z+10).toNat+(r.1-X).toNat := by omega
    rwa [he]

theorem live_or (X Y : Int) (a b : Nat) (r : Point) :
    live X Y (a ||| b) r ↔ live X Y a r ∨ live X Y b r := by
  simp only [live,Nat.testBit_or,Bool.or_eq_true,and_or_left]

theorem disj_zero (X Y : Int) {a b : Nat}
    (hd : ∀ r, live X Y a r → ¬ live X Y b r) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  let r : Point := (X+(i%16:Nat),Y+(i/16:Nat)-64)
  have hf : Frame (rel X Y r) := by simp only [r,Frame,rel]; omega
  have hi : cell (rel X Y r) = i := by simp only [r,cell,rel]; omega
  have h : ¬(a.testBit i = true ∧ b.testBit i = true) := by
    rintro ⟨ha,hb⟩
    exact hd r ⟨hf,hi.symm ▸ ha⟩ ⟨hf,hi.symm ▸ hb⟩
  simp [Nat.testBit_and,←Bool.not_eq_true,h]

theorem cell_inj {p q : Point} (hp : Frame p) (hq : Frame q) :
    cell p = cell q ↔ p=q := by
  unfold Frame at *
  unfold cell
  rw [Prod.ext_iff]
  omega

structure Linked (lib : Pool) (X Y parity : Int) (n : Nat) (s : State) (b : Nat) (P : Ink) : Prop where
  stash : Stash lib X parity n P
  disj : ∀ r, live X Y b r → ¬ P r
  board : ∀ r, X ≤ r.1 → (s.board r = true ↔ live X Y b r ∨ P r)

variable {s : State} {b : Nat}

theorem live_xor {r : Point} (hf : Frame (rel X Y p)) :
    live X Y (b ^^^ 2^cell (rel X Y p)) r ↔
      if r=p then ¬ live X Y b p else live X Y b r := by
  by_cases he : r=p
  · subst r
    simp [live,hf,Nat.testBit_xor]
  · by_cases hr : Frame (rel X Y r)
    · have hne : cell (rel X Y p) ≠ cell (rel X Y r) := by
        intro h
        exact he ((rel_inj X Y _ _).mp ((cell_inj hf hr).mp h)).symm
      simp [he,live,Nat.testBit_xor,hne]
    · simp [he,live,hr]

theorem Linked.read (a : Linked lib X Y parity n s b P)
    (hf : Frame (rel X Y s.pos)) (hp : ¬ P s.pos) :
    s.board s.pos = b.testBit (cell (rel X Y s.pos)) := by
  have hx : X ≤ s.pos.1 := by simp only [Frame,rel] at hf; omega
  have h := a.board _ hx
  simp only [live,hf,true_and,hp,or_false] at h
  exact Bool.eq_iff_iff.mpr h

theorem Linked.step (a : Linked lib X Y parity n s b P) (hf : Frame (rel X Y s.pos))
    (hp : ¬ P s.pos) :
    Linked lib X Y parity n (LangtonsAnt.step s) (b ^^^ 2^cell (rel X Y s.pos)) P := by
  refine ⟨a.stash, ?_, ?_⟩
  · intro r hr
    rw [live_xor hf] at hr
    split at hr
    · subst r; exact hp
    · exact a.disj r hr
  · intro r hr
    change flip s.board s.pos r = true ↔ _
    rw [live_xor hf]
    by_cases he : r=s.pos
    · subst r
      have h := a.board _ hr
      simp only [hp,or_false] at h
      simp [flip_same,hp,←h]
    · rw [ite_eq_right he,flip_other _ he]
      exact a.board r hr

theorem Linked.merge {Z : Int} {g m : Nat} {Q : Ink}
    (a : Linked lib X Y parity n s b P) (hz : -54 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r)
    (hd : ∀ r, ink X Z g r → ¬ Q r) (ht : Stash lib X parity m Q) :
    Linked lib X Y parity m s (place g (Z-Y) ||| b) Q := by
  refine ⟨ht,?_,?_⟩
  · intro r hr
    rw [live_or,live_place X Y Z g r hz] at hr
    rcases hr with hr|hr
    · exact hd _ hr
    · exact fun h => a.disj _ hr ((hq r).mpr (.inr h))
  · intro r hr
    rw [a.board _ hr,hq,live_or,live_place X Y Z g r hz,or_assoc]
    exact or_left_comm


def Clear (X Y : Int) (u : Nat) (P : Ink) : Prop :=
  ∀ r, live X Y u r → ¬ P r

variable {u : Nat}

theorem Clear.touch (h : Clear X Y u P) (hf : Frame (rel X Y p)) (hp : ¬P p) :
    Clear X Y (u ||| 2^cell (rel X Y p)) P := by
  intro r hr
  rw [live_or] at hr
  rcases hr with hr|⟨hfr,hbit⟩
  · exact h r hr
  · rw [Nat.testBit_two_pow] at hbit
    have he := of_decide_eq_true hbit
    have hp' := (rel_inj X Y p r).mp ((cell_inj hf hfr).mp he)
    exact hp' ▸ hp

theorem Clear.split {g : Nat} {Z : Int} {Q : Ink}
    (h : Clear X Y u P) (a : Linked lib X Y parity n s b P) (hz : -54 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r) :
    place g (Z-Y) &&& (b ||| u) = 0 ∧ Clear X Y u Q := by
  constructor
  · refine disj_zero X Y ?_
    intro r hr hr'
    have hp := (hq r).mpr (.inl ((live_place X Y Z g r hz).mp hr))
    rcases (live_or X Y b u r).mp hr' with hl|hl
    · exact a.disj r hl hp
    · exact h r hl hp
  · intro r hr hr'
    exact h _ hr ((hq r).mpr (.inr hr'))

#print axioms Stash.take
#print axioms Linked.step
#print axioms Clear.touch

end LangtonsAnt.FreshPieces.Eight

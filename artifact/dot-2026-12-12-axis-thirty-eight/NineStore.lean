import NineMachine
import EightStore

/-! In addition to counting launches, maintain a lower bound on
crossings earned by disjoint passive pieces. The geometric and
read-avoidance invariants are those of the eight-launch machine. -/

namespace LangtonsAnt.FreshPieces.Nine

inductive Stash (X parity : Int) : Nat → Nat → Ink → Prop
  | nil : Stash X parity 0 0 (fun _ => False)
  | cons {k n w g : Nat} {Y : Int} {P : Ink}
      (hk : 0 < k) (hg : Stored k g) (hy : (X+Y+1)%2 = parity)
      (hd : ∀ r, Eight.ink X Y (bits g) r → ¬ P r) (ht : Stash X parity n w P) :
      Stash X parity (k+n) (fee g+w) (fun r => Eight.ink X Y (bits g) r ∨ P r)

variable {n w : Nat} {X Y parity : Int} {P : Ink} {p : Point}

theorem Stash.take (h : Stash X parity n w P) (hp : P p) :
    ∃ (k m f g : Nat) (Y : Int) (Q : Ink),
      0 < k ∧ k+m=n ∧ fee g+f=w ∧ Stored k g ∧ (X+Y+1)%2=parity ∧
      Eight.ink X Y (bits g) p ∧ (∀ r, P r ↔ Eight.ink X Y (bits g) r ∨ Q r) ∧
      (∀ r, Eight.ink X Y (bits g) r → ¬ Q r) ∧ Stash X parity m f Q := by
  induction h with
  | nil => contradiction
  | @cons k n w g Y P hk hg hy hd ht ih =>
    rcases hp with hp|hp
    · exact ⟨k,n,w,g,Y,P,hk,rfl,rfl,hg,hy,hp,fun _ => Iff.rfl,hd,ht⟩
    · obtain ⟨j,m,f,b,Z,Q,hj,hm,hf,hb,hz,hp,hq,hdis,ht'⟩ := ih hp
      refine ⟨j,k+m,fee g+f,b,Z,fun r => Eight.ink X Y (bits g) r ∨ Q r,hj,
        by omega,by omega,hb,hz,hp,?_,?_,.cons hk hg hy ?_ ht'⟩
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

structure Linked (X Y parity : Int) (n w : Nat) (s : State) (b : Nat) (P : Ink) : Prop where
  stash : Stash X parity n w P
  disj : ∀ r, Eight.live X Y b r → ¬ P r
  board : ∀ r, X ≤ r.1 → (s.board r = true ↔ Eight.live X Y b r ∨ P r)

variable {s : State} {b : Nat}

theorem Linked.read (a : Linked X Y parity n w s b P)
    (hf : Eight.Frame (rel X Y s.pos)) (hp : ¬ P s.pos) :
    s.board s.pos = b.testBit (Eight.cell (rel X Y s.pos)) := by
  have hx : X ≤ s.pos.1 := by simp only [Eight.Frame,rel] at hf; omega
  have h := a.board _ hx
  simp only [Eight.live,hf,true_and,hp,or_false] at h
  exact Bool.eq_iff_iff.mpr h

theorem Linked.step (a : Linked X Y parity n w s b P) (hf : Eight.Frame (rel X Y s.pos))
    (hp : ¬ P s.pos) :
    Linked X Y parity n w (LangtonsAnt.step s) (b ^^^ 2^Eight.cell (rel X Y s.pos)) P := by
  refine ⟨a.stash, ?_, ?_⟩
  · intro r hr
    rw [Eight.live_xor hf] at hr
    split at hr
    · subst r; exact hp
    · exact a.disj r hr
  · intro r hr
    change flip s.board s.pos r = true ↔ _
    rw [Eight.live_xor hf]
    by_cases he : r=s.pos
    · subst r
      have h := a.board _ hr
      simp only [hp,or_false] at h
      simp [flip_same,hp,←h]
    · rw [ite_eq_right he,flip_other _ he]
      exact a.board r hr

theorem Linked.merge {Z : Int} {g m f : Nat} {Q : Ink}
    (a : Linked X Y parity n w s b P) (hz : -54 ≤ Z-Y)
    (hq : ∀ r, P r ↔ Eight.ink X Z g r ∨ Q r)
    (hd : ∀ r, Eight.ink X Z g r → ¬ Q r) (ht : Stash X parity m f Q) :
    Linked X Y parity m f s (Eight.place g (Z-Y) ||| b) Q := by
  refine ⟨ht,?_,?_⟩
  · intro r hr
    rw [Eight.live_or,Eight.live_place X Y Z g r hz] at hr
    rcases hr with hr|hr
    · exact hd _ hr
    · exact fun h => a.disj _ hr ((hq r).mpr (.inr h))
  · intro r hr
    rw [a.board _ hr,hq,Eight.live_or,Eight.live_place X Y Z g r hz,or_assoc]
    exact or_left_comm


variable {u : Nat}

theorem split_piece {g : Nat} {Z : Int} {Q : Ink}
    (h : Eight.Clear X Y u P) (a : Linked X Y parity n w s b P) (hz : -54 ≤ Z-Y)
    (hq : ∀ r, P r ↔ Eight.ink X Z g r ∨ Q r) :
    Eight.place g (Z-Y) &&& (b ||| u) = 0 ∧ Eight.Clear X Y u Q := by
  constructor
  · refine Eight.disj_zero X Y ?_
    intro r hr hr'
    have hp := (hq r).mpr (.inl ((Eight.live_place X Y Z g r hz).mp hr))
    rcases (Eight.live_or X Y b u r).mp hr' with hl|hl
    · exact a.disj r hl hp
    · exact h r hl hp
  · intro r hr hr'
    exact h _ hr ((hq r).mpr (.inr hr'))

#print axioms Stash.take
#print axioms Linked.step
#print axioms split_piece

end LangtonsAnt.FreshPieces.Nine


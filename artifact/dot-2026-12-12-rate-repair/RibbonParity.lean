import RibbonWarmed

/-!
# A parity check on successive records of one axis

The arrival heading is repeated at the second record when the
old span is large enough. In that heading the net advance is one.
Exactly half of the moves are on the active axis, so their count
is odd. In particular the gap is two modulo four.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

def ParityCheck (f : Nat → Prop) : Prop :=
  ∀ l r : Nat, l<r → r-l≤104 → l%2=r%2 → f l → f r →
    (∀ i, l<i → i<r → i%2=l%2 → ¬f i) → (r-l)%4=2

def WideAt (s : State) (a b c d : Int) (t : Nat) : Prop :=
  52≤width s a b t ∧ 52≤width (rotateState .east s) c d t

variable {s : State} {a b c d : Int} {j t n : Nat}

theorem Link.parity (h : Link s j n) : n%4=2 := by
  have he := h.facing
  rw [run_add] at he
  have hd := congrArg Direction.horizontal he
  rw [axis] at hd
  have hn : n%2=0 := by
    by_cases hh : n%2=0
    · exact hh
    rw [ite_eq_right hh] at hd
    cases hx : (run s j).dir.horizontal <;> rw [hx] at hd <;> contradiction
  have ht := travel (run s j).dir (run s j) n
  rw [←run_add,stride,ite_eq_left rfl,h.next] at ht
  unfold Reach at ht
  omega

theorem WideAt.later (h : WideAt s a b c d t) (hj : t≤j) : WideAt s a b c d j :=
  ⟨Nat.le_trans h.1 (width_mono _ _ _ hj),Nat.le_trans h.2 (width_mono _ _ _ hj)⟩

theorem WideAt.check (h : WideAt s a b c d t) (hs : InkRectangle s a b c d) :
    ParityCheck (fun i => record s a b c d (t+i)=true) := by
  intro l r hl hr he ha hb hm
  have hw := h.later (Nat.le_add_right t l)
  have hv : arrivalX s (t+r)=arrivalX s (t+l) := by
    rw [arrival_shift,arrival_shift,he]
  have hn (i : Nat) (hi : 0<i) (hk : i<r-l) (hf : record s a b c d (t+l+i)=true) :
      arrivalX s (t+l+i)≠arrivalX s (t+l) := by
    rw [Nat.add_assoc] at hf
    have hg : (l+i)%2≠l%2 := fun hu => hm (l+i) (by omega) (by omega) hu hf
    rw [arrival_shift,ite_eq_right (by omega)]
    cases arrivalX s (t+l) <;> decide
  cases hx : arrivalX s (t+l) with
  | true =>
    have ht : Pair s a b (t+l) (r-l) := by
      refine ⟨by omega,Nat.le_trans (by omega : (r-l+1)/2≤52) hw.1,?_,?_,?_⟩
      · rw [(record_axes s a b c d _).1,ha,hx];rfl
      · rw [show t+l+(r-l)=t+r by omega,(record_axes s a b c d _).1,hb,hv,hx];rfl
      intro i hi hk
      rw [(record_axes s a b c d _).1]
      apply Bool.eq_false_iff.mpr
      rw [Ne,Bool.and_eq_true]
      exact fun hh => hn i hi hk hh.1 (hh.2.trans hx.symm)
    exact (link ht (fun p hp => (hs p hp).1)).parity
  | false =>
    have ht : Pair (rotateState .east s) c d (t+l) (r-l) := by
      refine ⟨by omega,Nat.le_trans (by omega : (r-l+1)/2≤52) hw.2,?_,?_,?_⟩
      · rw [(record_axes s a b c d _).2,ha,hx];rfl
      · rw [show t+l+(r-l)=t+r by omega,(record_axes s a b c d _).2,hb,hv,hx];rfl
      intro i hi hk
      rw [(record_axes s a b c d _).2]
      apply Bool.eq_false_iff.mpr
      rw [Ne,Bool.and_eq_true,Bool.not_eq_true']
      exact fun hh => hn i hi hk hh.1 (hh.2.trans hx.symm)
    exact (link ht (fun p hp => (hs (rotatePoint (inverseRotation .east) p) hp).2)).parity

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Link.parity
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.WideAt.later
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.WideAt.check

import WheelStandard

/-!
# Arithmetic description of the two-mark rotations
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

/-- Equality on n consecutive observations beginning at offset 0. -/
def Same (u v : Nat → Bool) (n : Nat) := ∀ i<n, u i=v i

/-- Location of reference residue r in phase j. -/
def idx (j r : Nat) : Nat := (104+r-j)%104

/-- Either order is allowed. Both marks are at least ten ticks apart,
and either mark fixes the other's residue modulo four. -/
structure Two (w : Nat → Bool) (a b : Nat) : Prop where
  ha : a<104
  hb : b<104
  far : a+10≤b ∨ b+10≤a
  code : b%4=(a+2)%4
  marked : ∀ i<104, w i=true ↔ i=a ∨ i=b

def Twin (w : Nat → Bool) : Prop := ∃ a b, Two w a b

variable {u v w : Nat → Bool} {j i r a b n : Nat}

theorem Same.flip (h : Same u v n) : Same v u n := fun _ hi => (h _ hi).symm

theorem idx_iff (hj : j<104) (hr : r<104) (hi : i<104) :
    (j+i)%104=r ↔ i=idx j r := by
  unfold idx;omega

theorem even_two (hj : j<104) :
    Two (view pulse .even j) (idx j 4) (idx j 94) := by
  refine ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),?_,?_,?_⟩
  · unfold idx;omega
  · unfold idx;omega
  intro i hi
  rw [even_marks,idx_iff hj (show 4<104 by decide) hi,idx_iff hj (by decide : 94<104) hi]

theorem odd_two (hj : j<104) :
    Two (view pulse .odd j) (idx j 37) (idx j 47) := by
  refine ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),?_,?_,?_⟩
  · unfold idx;omega
  · unfold idx;omega
  intro i hi
  rw [odd_marks,idx_iff hj (show 37<104 by decide) hi,idx_iff hj (by decide : 47<104) hi]

theorem Two.flip (h : Two w a b) : Two w b a := by
  have hg := h.code
  refine ⟨h.hb,h.ha,h.far.symm,by omega,fun i hi => ?_⟩
  rw [h.marked i hi,or_comm]

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Same.flip
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.idx_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.even_two
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.odd_two
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.Two.flip

import TallyKnown

/-!
# Numerical ingredients of the two-parameter budget

Each assertion is reduced in the kernel. The prices split the 104
phases into eight short groups solely to bound the peak allocation.
No count, deadline, trace or phase property is supplied as an axiom.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse SpanRay Pocket
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private instance (i j : Fin 104) : Decidable (Bill i j) := by
  unfold Bill;infer_instance

private instance (j : Fin 104) : Decidable (Leads j) := by
  unfold Leads;infer_instance

private instance (r c : Nat) (s : Shot) : Decidable (Wins r c s) := by
  unfold Wins;infer_instance

private def Slice (u : Nat) : Prop := ∀ i : Fin 104, i.val/13=u →
    ∀ (w : Fin 11) (e : Fin 2), Bill i (ray w e)

private theorem slice0 : Slice 0 := by unfold Slice;decide +kernel
private theorem slice1 : Slice 1 := by unfold Slice;decide +kernel
private theorem slice2 : Slice 2 := by unfold Slice;decide +kernel
private theorem slice3 : Slice 3 := by unfold Slice;decide +kernel
private theorem slice4 : Slice 4 := by unfold Slice;decide +kernel
private theorem slice5 : Slice 5 := by unfold Slice;decide +kernel
private theorem slice6 : Slice 6 := by unfold Slice;decide +kernel
private theorem slice7 : Slice 7 := by unfold Slice;decide +kernel

theorem prices : PriceOK := by
  intro i
  have cases : i.val/13=0 ∨ i.val/13=1 ∨ i.val/13=2 ∨ i.val/13=3 ∨ i.val/13=4 ∨ i.val/13=5 ∨ i.val/13=6 ∨ i.val/13=7 := by omega
  rcases cases with h|h|h|h|h|h|h|h
  · exact slice0 i h
  · exact slice1 i h
  · exact slice2 i h
  · exact slice3 i h
  · exact slice4 i h
  · exact slice5 i h
  · exact slice6 i h
  · exact slice7 i h

theorem counted : CountOK := by unfold CountOK;decide +kernel
theorem small_cases : SmallOK := by unfold SmallOK;decide +kernel
theorem inner : NearOK := by unfold NearOK;decide +kernel
theorem dots_early : DotOK := by unfold DotOK;decide +kernel
theorem bases : BaseOK := by unfold BaseOK;decide +kernel
theorem small_caps : TightOK := by unfold TightOK;decide +kernel

theorem evidence : Evidence :=
  ⟨⟨counted,prices,small_cases,inner⟩,dots_early,bases,small_caps⟩

#print axioms prices
#print axioms counted
#print axioms small_cases
#print axioms inner
#print axioms dots_early
#print axioms bases
#print axioms small_caps
#print axioms evidence
end LangtonsAnt.Pigment.Tally

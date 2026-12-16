import DinghyCharge
import DinghySample

/-!
# Three source marks, two further edits

The only launch proof used here is SKIFF. New mark contacts,
preservation, the first read discrepancy and the eventual clock
are consequences of its abstract theorem.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Palette Ledger Strata
open Skiff (FirstAt)
set_option maxHeartbeats 840000

theorem actual :
    radius source=1 ∧ Bight.level .north target=6 ∧
    Skiff.High source 112 .north target ∧
    Skiff.Need (Sluice.profile source.toState 112 .north target) ∧
    ¬Inlet.Seen source.toState 112 .north target ∧
    ¬Sill.Vacant source.toState 112 .north target :=
  ⟨by decide,rfl,sample.high,sample.need,sample.high.separate sample.need⟩

theorem flight :
    Match source edited 132 ∧
    readColor source.toState 132=false ∧ readColor edited.toState 132=true ∧
    FirstAt edited 132 (5,3) ∧ FirstAt edited 222 (2,6) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom edited.toState 367 104 v ∧
      StandardHighwayFrom edited.toState 469 v :=
  sample.high.flight sample.need

theorem extension : Dock.Extension source edited 132 3 2 :=
  sample.high.install sample.need (by decide) (by decide)

def firstThree : List (Point × Nat) := [((0,1),3),((1,1),4),((1,-1),28)]
def five := firstThree++[((5,3),132),((2,6),222)]

theorem start : Schedule source firstThree := by
  refine ⟨rfl,by decide,?_⟩
  intro z m
  simp only [firstThree,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact sample.used.1
  · exact sample.used.2.1
  exact sample.used.2.2

theorem paid : Schedule edited five := by
  refine ⟨rfl,by decide,?_⟩
  intro z m
  rcases List.mem_append.mp m with h|h
  · apply before_match flight.1 (start.all z h)
    simp only [firstThree,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact flight.2.2.2.1
  exact flight.2.2.2.2.1

theorem deadlines (n : Nat) :
    (Covered source n ↔ 29≤n) ∧ (Covered edited n ↔ 223≤n) := by
  rw [start.full,paid.full]
  simp only [five,firstThree,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

theorem minimal : Minimal 3 (trace source) ∧ Minimal 5 (trace edited) := by
  have u : Quay.Live source := ⟨start.distinct,29,((deadlines 29).1.mpr (by decide))⟩
  have v : Quay.Live edited := ⟨paid.distinct,223,((deadlines 223).2.mpr (by decide))⟩
  exact ⟨u.min,v.min⟩

#print axioms actual
#print axioms flight
#print axioms extension
#print axioms start
#print axioms paid
#print axioms deadlines
#print axioms minimal
end LangtonsAnt.Pigment.Dinghy

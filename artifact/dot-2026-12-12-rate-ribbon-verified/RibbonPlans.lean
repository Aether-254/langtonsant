import RibbonCertificate
import RibbonRawPlan

/-!
# The final B plate replayed with the unfiltered output function

The same memoized jobs from the P7 scan are used as hints. Every
proof below concerns the *new* sink: none of the old P7 successes
is used to discharge an unfiltered case.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def rawSink_0 : Finish := Raw.project batchP7_0 bagP7.fuel Raw.candidate
def rawSink_1 : Finish := Raw.project batchP7_1 bagP7.fuel Raw.candidate
theorem rawProof_0_0 : Proven batchP7_0 rawSink_0 35 jobP7_0_0 := by unfold Proven; decide +kernel
theorem rawProof_0_1 : Proven batchP7_0 rawSink_0 36 jobP7_0_1 := combine (.cons rawProof_0_0 .nil) (by decide +kernel)
theorem rawProof_0_2 : Proven batchP7_0 rawSink_0 37 jobP7_0_2 := combine (.cons rawProof_0_1 .nil) (by decide +kernel)
theorem rawProof_0_3 : Proven batchP7_0 rawSink_0 38 jobP7_0_3 := combine (.cons rawProof_0_2 .nil) (by decide +kernel)
theorem rawProof_0_4 : Proven batchP7_0 rawSink_0 39 jobP7_0_4 := combine (.cons rawProof_0_3 .nil) (by decide +kernel)
theorem rawProof_0_5 : Proven batchP7_0 rawSink_0 40 jobP7_0_5 := combine (.cons rawProof_0_4 .nil) (by decide +kernel)
theorem rawProof_0_6 : Proven batchP7_0 rawSink_0 41 jobP7_0_6 := combine (.cons rawProof_0_5 .nil) (by decide +kernel)
theorem rawProof_0_7 : Proven batchP7_0 rawSink_0 42 jobP7_0_7 := combine (.cons rawProof_0_6 .nil) (by decide +kernel)
theorem rawProof_0_8 : Proven batchP7_0 rawSink_0 43 jobP7_0_8 := combine (.cons rawProof_0_7 .nil) (by decide +kernel)
theorem rawProof_0_9 : Proven batchP7_0 rawSink_0 44 jobP7_0_9 := combine (.cons rawProof_0_8 .nil) (by decide +kernel)
theorem rawHit_0 : Raw.test bagP7 false Raw.candidate 0=true := by
  exact Paint.begin (b:=batchP7_0) (out:=rawSink_0) (D:=(bagP7.get 0).D) (m:=(bagP7.get 0).active) (.cons rawProof_0_9 .nil) (by decide +kernel) (by decide +kernel)
theorem rawProof_1_0 : Proven batchP7_1 rawSink_1 36 jobP7_1_0 := by unfold Proven; decide +kernel
theorem rawProof_1_1 : Proven batchP7_1 rawSink_1 37 jobP7_1_1 := combine (.cons rawProof_1_0 .nil) (by decide +kernel)
theorem rawProof_1_2 : Proven batchP7_1 rawSink_1 38 jobP7_1_2 := combine (.cons rawProof_1_1 .nil) (by decide +kernel)
theorem rawProof_1_3 : Proven batchP7_1 rawSink_1 39 jobP7_1_3 := combine (.cons rawProof_1_2 .nil) (by decide +kernel)
theorem rawProof_1_4 : Proven batchP7_1 rawSink_1 40 jobP7_1_4 := combine (.cons rawProof_1_3 .nil) (by decide +kernel)
theorem rawProof_1_5 : Proven batchP7_1 rawSink_1 41 jobP7_1_5 := combine (.cons rawProof_1_4 .nil) (by decide +kernel)
theorem rawProof_1_6 : Proven batchP7_1 rawSink_1 42 jobP7_1_6 := combine (.cons rawProof_1_5 .nil) (by decide +kernel)
theorem rawProof_1_7 : Proven batchP7_1 rawSink_1 43 jobP7_1_7 := combine (.cons rawProof_1_6 .nil) (by decide +kernel)
theorem rawProof_1_8 : Proven batchP7_1 rawSink_1 44 jobP7_1_8 := combine (.cons rawProof_1_7 .nil) (by decide +kernel)
theorem rawHit_1 : Raw.test bagP7 false Raw.candidate 1=true := by
  exact Paint.begin (b:=batchP7_1) (out:=rawSink_1) (D:=(bagP7.get 1).D) (m:=(bagP7.get 1).active) (.cons rawProof_1_8 .nil) (by decide +kernel) (by decide +kernel)
theorem rawHit_2 : Raw.test bagP7 false Raw.candidate 2=true := by unfold Raw.test; decide +kernel
theorem rawHit_3 : Raw.test bagP7 false Raw.candidate 3=true := by unfold Raw.test; decide +kernel

theorem exitCheck : Raw.Audited bagP7 false Raw.candidate := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro g hg
  change g<4 at hg
  have eu : g=0 ∨ g=1 ∨ g=2 ∨ g=3 := by omega
  rcases eu with rfl|rfl|rfl|rfl
  · exact rawHit_0
  · exact rawHit_1
  · exact rawHit_2
  exact rawHit_3

theorem rawNegative : Plan true false initial 7 :=
  (.forward doneN0 (.forward doneN1 (.forward doneN2 (.forward doneN3 (.forward (E:=empty) doneN4 (.vacuous (L:=empty) (by decide)))))))

theorem rawPositive : Plan true true initial 7 :=
  (.forward doneP0 (.forward doneP1 (.forward doneP2 (.forward doneP3 (.forward doneP4 (.forward doneP5 (.forward doneP6 (.terminal exitCheck))))))))

theorem plans : Plans := ⟨rawNegative,rawPositive⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.rawHit_0
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.rawHit_1
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.rawHit_2
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.rawHit_3
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.exitCheck
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.rawNegative
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.rawPositive
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Plates.plans

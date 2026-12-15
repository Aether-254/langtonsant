import MeterDecide
import Fuse104

/-!
# Two different sharp read horizons for physical translation

One implication accepts *any* cyclic segment; the optimal classifier
tests only two offsets. Both concern physical translation from the
initial step, not the eventual onset of translation.
-/
namespace LangtonsAnt.Pigment.Meter
open Fuse
set_option maxHeartbeats 0
variable {f : FiniteState} {n cap : Nat}

def Moving (s : State) := ∃ v, HighwayFrom s 0 104 v

theorem moving_iff (f : FiniteState) : Moving f.toState ↔ Immediate f.toState :=
  (translation_iff f).trans (periodic_iff f.finiteSupport)

theorem physical_segment :
    (∀ f : FiniteState, f.black.length≤11 → Segment f.toState n → Moving f.toState)
      ↔ 100≤n := by
  simp only [moving_iff]
  exact exact_threshold

theorem physical_finite :
    (∃ n, ∀ f : FiniteState, f.black.length≤cap → Segment f.toState n → Moving f.toState)
      ↔ cap≤11 := by
  simp only [moving_iff]
  exact finite_threshold

theorem physical_screen (small : f.black.length≤11) (long : 96≤n) :
    screen (sample f.toState n)=true ↔ Moving f.toState :=
  (screen_iff small long).trans (moving_iff f).symm

theorem physical_allowed (small : f.black.length≤11) :
    Moving f.toState ↔ Window f.toState 12 80 ∨ Window f.toState 83 96 :=
  (moving_iff f).trans (allowed small)

theorem physical_cutoff (cap n : Nat) :
    (ColorJudge Moving cap n ↔ cap≤10 ∨ (cap=11 ∧ 96≤n)) ∧
    (PoseJudge Moving cap n ↔ cap≤10 ∨ (cap=11 ∧ 96≤n)) :=
  cutoff moving_iff

theorem physical_twins {c : Nat} {g : FiniteState} (h : Twins n c f g) :
    Moving f.toState ∧ ¬Moving g.toState :=
  ⟨(moving_iff f).mpr h.good,fun m => h.bad ((moving_iff g).mp m)⟩

#print axioms moving_iff
#print axioms physical_segment
#print axioms physical_finite
#print axioms physical_screen
#print axioms physical_allowed
#print axioms physical_cutoff
#print axioms physical_twins
end LangtonsAnt.Pigment.Meter

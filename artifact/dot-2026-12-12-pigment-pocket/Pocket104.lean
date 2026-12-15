import PocketData
import Meter104

/-!
# Physical 104-step translation: the exact radius threshold

A length n observation reads indices 0 through n−1, inclusive.
At R≥3 the lower witnesses agree up to and including index n−2 and first
disagree at index n−1, where n is the stated threshold. The claim is
translation from time zero; failure allows a later standard onset.
-/
namespace LangtonsAnt.Pigment.Pocket
open SpanRay
set_option maxHeartbeats 0
variable {R n : Nat} {f : FiniteState}

theorem physical_cutoff (R : Nat) (n : Nat) :
    (ColorJudge Meter.Moving R n ↔ budget R≤n) ∧
    (PoseJudge Meter.Moving R n ↔ budget R≤n) :=
  cutoff plan targets Meter.moving_iff

theorem physical_screen (long : budget R≤n) (old : Bounded f.toState R) :
    screen R (Meter.sample f.toState n)=true ↔ ∃ v, HighwayFrom f.toState 0 104 v :=
  (identifies plan long old).trans (Meter.moving_iff f).symm

theorem physical_pair (enough : 3≤R) :
    ∃ f g : FiniteState, f.black.Nodup ∧ g.black.Nodup ∧ f.black.length=g.black.length ∧
      12≤f.black.length ∧ f.black.length≤23 ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      (∀ k≤budget R-1, (run f.toState k).pos=(run g.toState k).pos ∧
        (run f.toState k).dir=(run g.toState k).dir) ∧
      (∀ k<budget R-1, readColor f.toState k=readColor g.toState k) ∧
      readColor f.toState (budget R-1)≠readColor g.toState (budget R-1) ∧
      (∃ v, HighwayFrom f.toState 0 104 v) ∧ ¬∃ v, HighwayFrom g.toState 0 104 v := by
  obtain ⟨c,f,g,lo,hi,t,a,b,d⟩ := pair plan targets enough
  exact ⟨f,g,t.left,t.right,t.sizeL.trans t.sizeR.symm,by rw [t.sizeL];exact lo,
    by rw [t.sizeL];exact hi,a,b,t.motion,t.same,d,Meter.physical_twins t⟩

theorem no_motion (small : R≤2) (old : Bounded f.toState R) :
    ¬∃ v, HighwayFrom f.toState 0 104 v := by
  intro h
  have l := minimum capacities old ((Meter.moving_iff f).mp h)
  omega

#print axioms no_motion
#print axioms physical_cutoff
#print axioms physical_screen
#print axioms physical_pair
end LangtonsAnt.Pigment.Pocket

import SpanRayFinal
import Meter104

/-!
# Physical 104-step translation: the exact radius threshold

A length n observation reads indices 0 through n−1, inclusive.
The lower witnesses agree up to and including index n−2 and first
disagree at index n−1, where n is the stated threshold. The claim is
translation from time zero; failure allows a later standard onset.
-/
namespace LangtonsAnt.Pigment.SpanRay
set_option maxHeartbeats 0
variable {R n : Nat} {f : FiniteState}

theorem physical_cutoff (big : 7≤R) (n : Nat) :
    (ColorJudge Meter.Moving R n ↔ (52*R+if R%2=0 then 81 else 71)≤n) ∧
    (PoseJudge Meter.Moving R n ↔ (52*R+if R%2=0 then 81 else 71)≤n) :=
  cutoff big Meter.moving_iff

theorem physical_screen (big : 7≤R) (long : horizon R≤n) (old : Bounded f.toState R) :
    screen (Meter.sample f.toState n)=true ↔ ∃ v, HighwayFrom f.toState 0 104 v :=
  (identifies big long old).trans (Meter.moving_iff f).symm

theorem physical_pair (big : 7≤R) :
    ∃ f g : FiniteState, f.black.Nodup ∧ g.black.Nodup ∧ f.black.length=g.black.length ∧
      12≤f.black.length ∧ f.black.length≤23 ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      (∀ k≤horizon R-1, (run f.toState k).pos=(run g.toState k).pos ∧
        (run f.toState k).dir=(run g.toState k).dir) ∧
      (∀ k<horizon R-1, readColor f.toState k=readColor g.toState k) ∧
      readColor f.toState (horizon R-1)≠readColor g.toState (horizon R-1) ∧
      (∃ v, HighwayFrom f.toState 0 104 v) ∧ ¬∃ v, HighwayFrom g.toState 0 104 v := by
  obtain ⟨c,f,g,lo,hi,t,a,b,d⟩ := pair big
  exact ⟨f,g,t.left,t.right,t.sizeL.trans t.sizeR.symm,by rw [t.sizeL];exact lo,
    by rw [t.sizeL];exact hi,a,b,t.motion,t.same,d,Meter.physical_twins t⟩

#print axioms physical_cutoff
#print axioms physical_screen
#print axioms physical_pair
end LangtonsAnt.Pigment.SpanRay

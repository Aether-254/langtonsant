import TallyData
import TallyMotion
import Meter104

/-!
# Sharp two-parameter read and motion complexity for period 104

R is an upper bound on initial Chebyshev distance from the head.
C is an upper bound on the initial number of black cells. A budget
n records n reads (indices 0 through n−1) or n moves (positions at
times 0 through n). The target is full pose translation from time
zero. It is not eventual onset.
-/
namespace LangtonsAnt.Pigment.Tally
open Meter SpanRay
set_option maxHeartbeats 0
variable {R C n : Nat} {f : FiniteState}

theorem colors (R C n : Nat) :
    (ReadsOnly Moving R C n ↔ toll R C≤n) ∧
    (Oriented Moving R C n ↔ toll R C≤n) ∧
    (Rich Moving R C n ↔ toll R C≤n) :=
  sharp evidence moving_iff

theorem motions (R C n : Nat) :
    (Parallax.Motion Moving R C n ↔ Parallax.possible R C ∧ toll R C≤n) ∧
    (CountMotion Moving R C n ↔ Parallax.possible R C ∧ toll R C≤n) :=
  complete_motion evidence moving_iff

theorem solve (b : Bounded f.toState R) (c : f.black.length≤C) (l : toll R C≤n) :
    screen R C (sample f.toState n)=true ↔ Moving f.toState :=
  (recognizes evidence.chart evidence.dots b c l).trans (moving_iff f).symm

theorem solve_oriented (b : Bounded f.toState R) (c : f.black.length≤C) (l : toll R C≤n) :
    motion R C n f.dir (Compass.steps f.toState n)=true ↔ Moving f.toState :=
  (motion_test evidence l b c).trans (moving_iff f).symm

theorem solve_motion (ok : Parallax.possible R C) (b : Bounded f.toState R)
    (nd : f.black.Nodup) (c : f.black.length≤C) (l : toll R C≤n) :
    positions R C n (Compass.steps f.toState n)=true ↔ Moving f.toState :=
  (positions_test evidence ok b nd c l).trans (moving_iff f).symm

theorem last (l : 0<toll R C) :
    ∃ f g : FiniteState, f.black.Nodup ∧ g.black.Nodup ∧
      f.black.length=g.black.length ∧ f.black.length≤C ∧
      Bounded f.toState R ∧ Bounded g.toState R ∧
      (∀ k≤toll R C-1, (run f.toState k).pos=(run g.toState k).pos ∧
        (run f.toState k).dir=(run g.toState k).dir) ∧
      (∀ k<toll R C-1, readColor f.toState k=readColor g.toState k) ∧
      readColor f.toState (toll R C-1)≠readColor g.toState (toll R C-1) ∧
      (∃ v, HighwayFrom f.toState 0 104 v) ∧ ¬∃ v, HighwayFrom g.toState 0 104 v := by
  obtain ⟨c,f,g,u,t,b,x,y⟩ := decisive evidence l
  exact ⟨f,g,t.left,t.right,t.sizeL.trans t.sizeR.symm,by rw [t.sizeL];exact u,
    b,x,t.motion,t.same,y,physical_twins t⟩

#print axioms colors
#print axioms motions
#print axioms solve
#print axioms solve_oriented
#print axioms solve_motion
#print axioms last
end LangtonsAnt.Pigment.Tally

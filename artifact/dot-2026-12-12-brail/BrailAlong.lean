import BrailContact

/-!
# The final right-hand contact is impossible

The travel bounds leave just one potential non-pivot contact
after index 16. It would need the adjacent pivot at 16, violating
the no-early-double-charge rule for a fresh record.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem beyond (a : Bow s x) (b : 16<i) (l : i<24)
    (h : (run s i).pos=(x+1-y,y-x-1)) (ny : y≠2) : y=1 ∨ i=18 ∧ y=0 := by
  have c : weight (run s i).pos=0 := by rw [h];unfold weight;omega
  have g := clock a.toLaunch c
  have d := a.right (i:=i) (by omega)
  have k : y≤2 := by
    apply Int.le_of_not_gt
    intro u
    have v := a.deadline l c (by rw [h];simp only;omega)
    omega
  rw [h] at d
  simp only at d;omega

theorem reject (z : Span f r t (n+3) o p) (l : n+3=t+26)
    (a : Bow (viewed f.toState t r o) x)
    (h : (run (viewed f.toState t r o) 18).pos=(x+1,-x-1)) : False := by
  rcases credit a.toDock with w|⟨w,g⟩|g
  · have v := near a.toLaunch
    rw [h] at v
    simp only at v;omega
  · have v := west (i:=18) g.tip (by decide)
    rw [h] at v
    simp only at v;omega
  exact cut z l a g h

#print axioms beyond
#print axioms reject
end LangtonsAnt.Pigment.Brail

import ForelandAxis
import ForelandLift

/-!
# All clipped-board endpoints and Lipschitz observables

Combining the four signed bounds gives the sup distance
from the original head, on the single clipped-state replay.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem Early.square (e : Early s N B) (u : EastClock) :
    42*box (run s N).pos s.pos≤N+charge B := by
  have a := e.axis u .north
  have b := e.axis u .east
  have c := e.axis u .south
  have d := e.axis u .west
  simp only [rotatePoint] at a b c d
  unfold box;omega

def Scale (F : Point → Int) (L : Nat) : Prop :=
  ∀ p q, (L:Int)*(F p-F q)≤42*(box p q:Int)

theorem Scale.local_bound (a : Scale F L) (u : EastClock) :
    Local F L charge := by
  intro s N B e
  exact Int.le_trans (a _ _) (by have w := e.square u;omega)

def cost (L : Nat) := fee charge L

theorem Scale.clock (a : Scale F L) (g : Slope F) (u : EastClock) :
    Clock F L (cost L) :=
  (a.local_bound u).clock g (Nat.le_refl L)

theorem box_swap (p q : Point) : box p q=box q p := by
  have neg (x y : Int) : (x-y).natAbs=(y-x).natAbs := by omega
  unfold box
  rw [neg p.1 q.1,neg p.2 q.2]

theorem Scale.slope (a : Scale F 42) : Slope F := by
  intro p d
  have b := a (move p d) p
  have c := a p (move p d)
  rw [box_swap] at c
  have v := neighbor p d
  omega

#print axioms Early.square
#print axioms Scale.local_bound
#print axioms Scale.clock
#print axioms box_swap
#print axioms Scale.slope
end LangtonsAnt.Foreland

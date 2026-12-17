import TackTrain

/-!
# An abstract weighted train envelope

X is the horizontal coordinate after inverse rotation, not
the coordinate in the ambient chart. The bound is signed.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

def score (r : Direction) (p : Point) := 14*Bight.level r p+2*X r p

theorem score_eq (r : Direction) (p : Point) :
    score r p=16*X r p+14*Y r p := by
  rw [score,coordinates]
  omega

structure Law (f : FiniteState) (K : Nat) : Prop where
  high : 2*(radius f:Int)+3≤K
  train : ∀ {r t o u p d}, Train f.toState r t o u p d → (K:Int)<Bight.level r o →
    score r p-score r o≤(u:Int)-t+8

#print axioms score_eq
end LangtonsAnt.Pigment.Ballast

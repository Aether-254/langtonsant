import OutriggerDrift

/-!
# The chiral square in physical coordinates

A quarter-turn changes (16,14) to a vector with opposite
signs, not a permutation with both components positive.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

def Box (p : Point) (P : Nat) : Prop :=
  (16*p.1+14*p.2).natAbs≤P ∧ (14*p.1-16*p.2).natAbs≤P

theorem box_iff {P : Nat} : Box p P ↔ ∀ r, score r p≤(P:Int) := by
  constructor
  · intro h r
    unfold Box at h
    cases r <;> simp only [score_eq,X,Y,inverseRotation,rotatePoint] <;> omega
  intro h
  have a := h .north
  have b := h .east
  have c := h .south
  have d := h .west
  simp only [score_eq,X,Y,inverseRotation,rotatePoint] at a b c d
  unfold Box;omega


#print axioms box_iff
end LangtonsAnt.Pigment.Ballast

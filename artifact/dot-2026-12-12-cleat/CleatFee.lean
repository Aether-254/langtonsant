import CleatDebit

/-!
# Paid counts plus endpoint allowance

If a 10-gap ends fewer than six updates before the inspected
endpoint, an extra six are allowed for its residual.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

def Late (f : FiniteState) (r : Direction) (t v : Nat) :=
  ∃ j, j≤v ∧ v<j+6 ∧ Ends f r t 10 j

noncomputable def cost (f : FiniteState) (r : Direction) (t v : Nat) :=
  paid f r t v + (if Late f r t v then 12 else 6)

theorem empty (a : count f r t 10 v=0) (b : count f r t 18 v=0) :
    cost f r t v=6 := by
  have x : ¬Late f r t v := by
    rintro ⟨j,l,_,h⟩
    have m := (positive (v:=v)).mpr ⟨j,l,h⟩
    omega
  rw [cost,paid,a,b,ite_eq_right x]


#print axioms empty
end LangtonsAnt.Pigment.Cleat

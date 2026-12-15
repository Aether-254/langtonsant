import LoomForm

/-!
# Dual-rail encoding

Only the disjoint pairs 01 and 10 are used. Neither is below
the other in coordinatewise Boolean order.
-/
namespace LangtonsAnt.Pigment.Loom
set_option maxHeartbeats 500000
variable {xs ys : List Bool}

def dual : List Bool → List Bool
  | [] => []
  | x::xs => x::(!x)::dual xs

theorem dual_size (xs : List Bool) : (dual xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dual,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem dual_order : Quilt.Fits (dual xs) (dual ys) ↔ xs=ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil =>
      cases ys
      · rfl
      contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rw [dual,dual,Quilt.Fits,Quilt.Fits] at h
        have v := ih h.2.2
        have f : x=y := by cases x <;> cases y <;> simp_all
        rw [f,v]
  rintro rfl
  exact Quilt.refl _

#print axioms dual_size
#print axioms dual_order
end LangtonsAnt.Pigment.Loom

import JunctionFrame

/-!
# Charging a junction to its arms

Rotate towards a nearest corner. A northeast path of W steps in those
coordinates cannot remain at the junction, regardless of the original
orientation, heading or colors.
-/

namespace LangtonsAnt.RangePower.Junction
open AxialCurrent (hot_path_of_many_visits)
noncomputable section

variable {X Y : Int} {W n K : Nat} {s : State}

theorem corner (X Y : Int) (W : Nat) (p : Point) :
    ∃ d, ∀ q, hub X Y W q → weight (rotatePoint d q)<weight (rotatePoint d p)+W := by
  by_cases hx : 2*p.1 < 2*X+W-1
  · by_cases hy : 2*p.2 < 2*Y+W-1
    · refine ⟨.south,?_⟩
      intro q h
      simp only [hub,stripe,weight,rotatePoint] at h ⊢;omega
    · refine ⟨.east,?_⟩
      intro q h
      simp only [hub,stripe,weight,rotatePoint] at h ⊢;omega
  · by_cases hy : 2*p.2 < 2*Y+W-1
    · refine ⟨.west,?_⟩
      intro q h
      simp only [hub,stripe,weight,rotatePoint] at h ⊢;omega
    · refine ⟨.north,?_⟩
      intro q h
      simp only [hub,stripe,weight,rotatePoint] at h ⊢;omega

theorem global (hs : ∀ q, ¬hub X Y W q → visits s n q ≤ K) (p : Point) :
    visits s n p + 8 ≤ 2*((K+4)*3^W) := by
  obtain ⟨d,hd⟩ := corner X Y W p
  rw [←rotate_visits s n d]
  apply Nat.le_of_not_gt
  intro hh
  obtain ⟨q,_,_,he,hv⟩ := (hot_path_of_many_visits hh).finish
  let r := rotatePoint (inverseRotation d) q
  have hq : rotatePoint d r = q := by
    cases d <;> simp [r,rotatePoint,inverseRotation]
  rw [←hq] at he hv
  have h : ¬hub X Y W r := by intro hu;have := hd r hu;omega
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (rotate_visits s n d r)) (hs r h)) hv

end
end LangtonsAnt.RangePower.Junction

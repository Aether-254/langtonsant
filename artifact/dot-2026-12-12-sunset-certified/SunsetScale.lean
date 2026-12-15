import Init

/-!
# Scaling the support line through the standard point

The arithmetic in this file is independent of the ant. If all points
lie above the line of slope 16/3 from (10,104), and none lies below
104, then every shallower nonnegative slope is supported there too.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Sunset

variable {A B P W : Int}

theorem scaled (ha : 0≤A) (hs : 3*A≤16*B)
    (hp : 104≤P) (hw : 16*W+152≤3*P) :
    A*W+(104*B-10*A) ≤ B*P := by
  have hx : 16*(A*(W-10)) ≤ 3*(A*(P-104)) := by
    rw [Int.mul_left_comm 16, Int.mul_left_comm 3]
    exact Int.mul_le_mul_of_nonneg_left (by omega) ha
  have hy := Int.mul_le_mul_of_nonneg_right hs (show 0≤P-104 by omega)
  rw [Int.mul_assoc,Int.mul_assoc 16] at hy
  simp only [Int.mul_sub A,Int.mul_sub B] at hx hy
  omega

theorem touches (ha : 0≤A) (hb : 0<B) (hs : 3*A≤16*B)
    (hp : 104≤P) (hw : 16*W+152≤3*P)
    (he : A*W+(104*B-10*A) = B*P) :
    P=104 ∨ (3*A=16*B ∧ 16*W+152=3*P) := by
  by_cases h : P=104
  · exact .inl h
  right
  have hx : 16*(A*(W-10)) ≤ 3*(A*(P-104)) := by
    rw [Int.mul_left_comm 16, Int.mul_left_comm 3]
    exact Int.mul_le_mul_of_nonneg_left (by omega) ha
  have he' : 16*(A*(W-10)) = 16*(B*(P-104)) := by
    rw [Int.mul_sub A,Int.mul_sub B];omega
  have heq : 3*A=16*B := by
    by_cases hq : 3*A=16*B
    · exact hq
    have hy := Int.mul_lt_mul_of_pos_right (show 3*A<16*B by omega)
      (show 0<P-104 by omega)
    rw [Int.mul_assoc,Int.mul_assoc 16] at hy
    omega
  refine ⟨heq,?_⟩
  by_cases hh : 16*W+152=3*P
  · exact hh
  have hy : 16*(A*(W-10)) < 3*(A*(P-104)) := by
    rw [Int.mul_left_comm 16,Int.mul_left_comm 3]
    exact Int.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [← Int.mul_assoc 3,heq,Int.mul_assoc 16 B] at hy
  omega

end LangtonsAnt.RankPorts.TwinWall.Sunset

import ShoalScale

/-! # Equality in the support cone -/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
variable {A B : Int}

theorem balance (ha : 0≤A) (hb : 0<B) (hs : 5*A≤28*B)
    {p w : Int} (hp : 104<p) (hw : 28*w+240≤5*p)
    (he : A*w+base A B=B*p) : 5*A=28*B ∧ 28*w+240=5*p := by
  have h₀ := Int.mul_pos hb (show 0<p-104 by omega)
  rw [Int.mul_sub] at h₀
  unfold base at he
  have hw₀ : 10<w := by
    apply Int.lt_of_not_ge
    intro hh
    have := Int.mul_le_mul_of_nonneg_left hh ha
    omega
  have h₁ := Int.mul_le_mul_of_nonneg_right hs (show 0≤w-10 by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left hw (Int.le_of_lt hb)
  rw [Int.mul_assoc,Int.mul_assoc 28,Int.mul_sub A,Int.mul_sub B] at h₁
  rw [Int.mul_add,Int.mul_left_comm B 28,Int.mul_left_comm B 5] at h₂
  constructor
  · apply Int.le_antisymm hs
    apply Int.le_of_not_gt
    intro hl
    have ht := Int.mul_lt_mul_of_pos_right hl (show 0<w-10 by omega)
    rw [Int.mul_assoc,Int.mul_assoc 28,Int.mul_sub A,Int.mul_sub B] at ht
    omega
  · apply Int.le_antisymm hw
    apply Int.le_of_not_gt
    intro hl
    have ht := Int.mul_lt_mul_of_pos_left hl hb
    rw [Int.mul_add,Int.mul_left_comm B 28,Int.mul_left_comm B 5] at ht
    omega

end LangtonsAnt.RankPorts.TwinWall.Shoal

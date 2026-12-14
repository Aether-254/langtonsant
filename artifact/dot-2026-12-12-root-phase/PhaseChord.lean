import PhaseLeak

/-!
# Interpolating the exact costs of two and three selected cells

The chord between the two capacities is an upper bound at every
integer class size. Its slope is truncated to zero for short windows.
-/

namespace LangtonsAnt.RangePower.Root.Phase
noncomputable section

private theorem integer_chord {u w x k : Nat} (hu : u ≤ 3*w) (h : x ≤ min (k*w) u) :
    x+3*(u-2*w) ≤ u+k*(u-2*w) := by
  by_cases hk : k ≤ 2
  · have hs : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hs with rfl|rfl|rfl <;> omega
  · have hv := Nat.mul_le_mul_right (u-2*w) (show 3 ≤ k by omega)
    omega

variable {A B K n : Nat} {s : State}

theorem chord (hu : A*n+3*A ≤ 3*(B*n+K))
    (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (xs : List Point) :
    (12-xs.length)*(A*n+3*A-2*(B*n+K)) ≤ 4*A*outside xs s n+12*A := by
  have hh (C : Hue) := integer_chord hu (class_min h C xs)
  let d := A*n+3*A-2*(B*n+K)
  have hm : 4*A*inside xs s n + 12*d ≤ 4*(A*n)+xs.length*d+12*A := by
    have h₀ := hh (false,false)
    have h₁ := hh (false,true)
    have h₂ := hh (true,false)
    have h₃ := hh (true,true)
    rw [←part_inside,←part_lengths]
    simp only [total,Nat.mul_add,Nat.add_mul]
    unfold d
    omega
  have ht := congrArg (fun v => 4*A*v) (complement xs s n)
  rw [Nat.mul_add,Nat.mul_assoc 4 A n] at ht
  rw [Nat.sub_mul]
  unfold d at hm
  omega

end
end LangtonsAnt.RangePower.Root.Phase

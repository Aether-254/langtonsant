import PhaseMass

/-!
# Four-class leakage from a single-site line

Assume 4A V ≤ B n + K with A = 2B + δ and δ ≤ B. For zero, one
or two chosen cells in a parity class, sum the site lines. At three
or more, use the phase budget 4 V_class ≤ n + 3. Both arguments fit
one affine upper bound in the number of chosen cells.
-/

namespace LangtonsAnt.RangePower.Root.Phase
noncomputable section

variable {A B K δ n : Nat} {s : State}

theorem class_min (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (C : Hue) (xs : List Point) :
    4*A*inside (part C xs) s n ≤
      min ((part C xs).length*(B*n+K)) (A*n+3*A) := by
  refine Nat.le_min.mpr ⟨list_bound h _,?_⟩
  simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul_left A (part_bound C xs s n)

theorem class_line (ha : A=2*B+δ) (hd : δ ≤ B)
    (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (C : Hue) (xs : List Point) :
    4*A*inside (part C xs) s n + 3*(δ*n) ≤
      A*n + (part C xs).length*(δ*n) + max (2*K) (3*A) := by
  have hu := class_min h C xs
  by_cases hm : (part C xs).length ≤ 2
  · have hv := Nat.mul_le_mul_right n hd
    have hw : A*n=2*(B*n)+δ*n := by rw [ha,Nat.add_mul,Nat.mul_assoc]
    have hs : (part C xs).length=0 ∨ (part C xs).length=1 ∨ (part C xs).length=2 := by omega
    rcases hs with hs|hs|hs <;> rw [hs] at hu ⊢ <;> omega
  · have hv := Nat.mul_le_mul_right (δ*n) (show 3 ≤ (part C xs).length by omega)
    omega

theorem mass_line (ha : A=2*B+δ) (hd : δ ≤ B)
    (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (xs : List Point) :
    4*A*inside xs s n + 12*(δ*n) ≤ 4*A*n+xs.length*(δ*n)+4*max (2*K) (3*A) := by
  have h₀ := class_line ha hd h (false,false) xs
  have h₁ := class_line ha hd h (false,true) xs
  have h₂ := class_line ha hd h (true,false) xs
  have h₃ := class_line ha hd h (true,true) xs
  rw [←part_inside,←part_lengths,Nat.mul_assoc 4 A n]
  simp only [total,Nat.mul_add,Nat.add_mul]
  omega

theorem escape (ha : A=2*B+δ) (hd : δ ≤ B)
    (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (xs : List Point) :
    (12-xs.length)*(δ*n) ≤ 4*A*outside xs s n+4*max (2*K) (3*A) := by
  have hu := mass_line ha hd h xs
  have ht := congrArg (fun v => 4*A*v) (complement xs s n)
  rw [Nat.mul_add] at ht
  rw [Nat.sub_mul]
  omega

end
end LangtonsAnt.RangePower.Root.Phase

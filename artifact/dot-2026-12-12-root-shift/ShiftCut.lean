import ShiftStep

/-!
# Paying for a strict improvement by cutting out empty intervals

A pointwise affine estimate with an additive loss K can be
strengthened strictly whenever intervals meeting every length-L
block have a uniform visit cap A and the price bL exceeds K.
-/

namespace LangtonsAnt.RangePower.Root.Shift

variable {a b K A L : Nat} {s : State} {n : Nat} {p : Point}

theorem miss (h : ¬ Meets s n p L) :
    ∃ i, i+L≤n ∧ visits (run s i) L p = 0 := by
  simp only [Meets,Classical.not_forall,not_exists,not_and] at h
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,hi,?_⟩
  rw [visits,Mouth.visits_eq]
  apply Picket.Time.empty
  intro j hj
  unfold Mouth.Pocket.Ten.trace
  rw [← run_add]
  exact he (i+j) (by omega) (by omega)

theorem surgery (hL : 0<L) (hK : K≤b*L)
    (h₀ : ∀ s p n, a*visits s n p ≤ b*n+K)
    (h₁ : ∀ s n p, Meets s n p L → visits s n p ≤ A)
    (s : State) (p : Point) (n : Nat) :
    (a*A+(b*L-K))*visits s n p ≤ b*A*n+b*A*L := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hm : Meets s n p L
    · have ht := Nat.mul_le_mul_left A (h₀ s p n)
      have he := Nat.mul_le_mul_left (b*L-K) (h₁ s n p hm)
      calc
        _ = A*(a*visits s n p) + (b*L-K)*visits s n p := by
          rw [Nat.add_mul,Nat.mul_comm a A,Nat.mul_assoc]
        _ ≤ A*(b*n+K) + (b*L-K)*A := Nat.add_le_add ht he
        _ = b*A*n + (K+(b*L-K))*A := by
          rw [Nat.mul_add,Nat.add_mul,←Nat.mul_assoc,Nat.mul_comm A b,
            Nat.mul_comm A K,Nat.add_assoc]
        _ = _ := by rw [Nat.add_sub_of_le hK];ac_rfl
    obtain ⟨i,hi,hz⟩ := miss hm
    have ht := ih i (by omega) s
    let r := n-(i+L)
    have hr : r<n := by unfold r;omega
    have hu := ih r hr (run s (i+L))
    have hn : i+L+r=n := Nat.add_sub_of_le hi
    rw [←hn,split,split s p i L,hz,Nat.add_zero,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega

theorem through_meets (ht : b*L>K)
    (h₀ : ∀ s p n, a*visits s n p ≤ b*n+K)
    (h : Through s p b a n) : Meets s n p L := by
  apply Classical.byContradiction
  intro hm
  obtain ⟨i,hi,hz⟩ := miss hm
  have hh := h _ hi
  rw [split,hz,Nat.add_zero,Nat.mul_add] at hh
  have := h₀ s p i
  omega

end LangtonsAnt.RangePower.Root.Shift

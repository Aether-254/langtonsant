import PhaseLeak

/-!
# A complementary estimate from full four-query blocks

Every parity class receives at least floor(n/4) queries. Deficient
classes must therefore account for actual queries outside the list.
-/

namespace LangtonsAnt.RangePower.Root.Phase
open Mouth (tally_step tally_mono)
noncomputable section
open scoped Classical

theorem sum_freq (s : State) (n : Nat) : total (fun C => freq C s n)=n := by
  unfold total freq
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have := ih (step s)
    simp only [tally_step]
    obtain ⟨a,b,hp⟩ : ∃ a b, hue s.pos=(a,b) := ⟨_,_,rfl⟩
    cases a <;> cases b <;>
      simp only [hp,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,and_self,
        and_true,and_false,↓reduceIte] at * <;> omega

theorem complete_block (C : Hue) (s : State) : freq C s 4=1 := by
  have ht := sum_freq s 4
  simp only [total] at ht
  have h₀ := class_cap (false,false) s 4
  have h₁ := class_cap (false,true) s 4
  have h₂ := class_cap (true,false) s 4
  have h₃ := class_cap (true,true) s 4
  obtain ⟨a,b⟩ := C
  cases a <;> cases b <;> omega

theorem class_floor (C : Hue) (s : State) (n : Nat) : n/4 ≤ freq C s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : 4 ≤ n
    · have hu : freq C s (4+(n-4)) = freq C s 4 + freq C (run s 4) (n-4) :=
        Picket.Mesh.tally_add _ _ _ _
      rw [Nat.add_sub_of_le hn,complete_block] at hu
      have ht := ih (n-4) (by omega) (run s 4)
      omega
    · omega

private theorem integer_floor {u w x y k : Nat} (hu : u ≤ 3*w)
    (h₀ : u ≤ y) (h₁ : x ≤ y) (h₂ : x ≤ k*w) :
    x+3*(u-2*w) ≤ y+k*(u-2*w) := by
  by_cases hk : k ≤ 2
  · have hs : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hs with rfl|rfl|rfl <;> omega
  · have hv := Nat.mul_le_mul_right (u-2*w) (show 3 ≤ k by omega)
    omega

variable {A B K n : Nat} {s : State}

theorem floor_pay (hu : 4*A*(n/4) ≤ 3*(B*n+K))
    (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (xs : List Point) :
    (12-xs.length)*(4*A*(n/4)-2*(B*n+K)) ≤ 4*A*outside xs s n := by
  have hh (C : Hue) : 4*A*inside (part C xs) s n + 3*(4*A*(n/4)-2*(B*n+K)) ≤
      4*A*freq C s n + (part C xs).length*(4*A*(n/4)-2*(B*n+K)) := by
    have ht : inside (part C xs) s n ≤ freq C s n :=
      tally_mono (f:=fun p => p ∈ part C xs) (g:=fun p => hue p=C)
        (fun _ he => of_decide_eq_true (List.mem_filter.mp he).2) s n
    exact integer_floor hu (Nat.mul_le_mul_left _ (class_floor C s n))
      (Nat.mul_le_mul_left _ ht) (list_bound h _)
  let d := 4*A*(n/4)-2*(B*n+K)
  have hm : 4*A*inside xs s n + 12*d ≤ 4*A*n+xs.length*d := by
    have h₀ := hh (false,false)
    have h₁ := hh (false,true)
    have h₂ := hh (true,false)
    have h₃ := hh (true,true)
    have ht := congrArg (fun v => 4*A*v) (sum_freq s n)
    rw [←part_inside,←part_lengths]
    simp only [total,Nat.mul_add,Nat.add_mul] at ht ⊢
    unfold d
    omega
  have ht := congrArg (fun v => 4*A*v) (complement xs s n)
  rw [Nat.mul_add] at ht
  rw [Nat.sub_mul]
  unfold d at hm
  omega

end
end LangtonsAnt.RangePower.Root.Phase

import BasinScreenIssue

/-!
# A clustered-residue bound, saturated at one charge per start

For q distinct dark residues and f starts of consecutive runs,
at most min(m,q+(w−1)f) width-w tests can be contaminated. This
bound remains valid when an arc wraps around residue zero and when
every residue is dark (f=0).
-/
namespace LangtonsAnt.Basin.Screen

def price (m q f R : Nat) := q+2*min m (q+2*f)+R*min m (q+8*f)

variable {xs : List Int} {m : Int}

theorem fronts_le (m : Int) (xs : List Int) : (fronts m xs).length≤xs.length :=
  List.length_filter_le _ _

theorem shadow_one (hn : Normal m xs) (hu : xs.Nodup) :
    (shadow m xs 1).length=xs.length := by
  apply Nat.le_antisymm
  · simpa using factor m xs 1
  · apply hu.length_le_of_subset
    intro x hx
    obtain ⟨hl,h'⟩ := hn x hx
    exact shadow_iff.mpr ⟨x,hx,0,by decide,by simp [Int.emod_eq_of_lt hl h']⟩

theorem count (hn : Normal m xs) (hm : 0≤m) (w : Nat) :
    (shadow m xs w).length≤min m.natAbs (xs.length+(w-1)*(fronts m xs).length) := by
  apply Nat.le_min.mpr
  refine ⟨?_,cluster hn w⟩
  by_cases hz : m=0
  · have he : xs=[] := by
      cases xs with
      | nil => rfl
      | cons x xs => have := hn x (by simp);omega
    rw [he];exact Nat.zero_le _
  exact cap (by omega) xs w

theorem cost_le (hn : Normal m xs) (hm : 0≤m) (hu : xs.Nodup) (R : Nat) :
    cost m xs R≤price m.natAbs xs.length (fronts m xs).length R := by
  unfold cost price
  rw [shadow_one hn hu]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (count hn hm 3)) _)
    (Nat.mul_le_mul_left R (count hn hm 9))

theorem comparison {m q f R : Nat} (hf : f≤q) :
    price m q f R≤q+2*min m (3*q)+R*min m (9*q) := by
  unfold price
  have := Nat.mul_le_mul_left R (show min m (q+8*f)≤min m (9*q) by omega)
  omega

theorem classes {m q f C R : Nat} (hq : q≤m) (hf : f≤q) (hc : q≤C) :
    price m q f R≤Tier.weight m R*C := by
  have hh (w : Nat) : min m (w*q)≤min w m*C := by
    by_cases ho : w≤m
    · rw [Nat.min_eq_left ho]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ hc)
    rw [Nat.min_eq_right (by omega : m≤w)]
    by_cases hz : C=0
    · rw [show q=0 by omega,Nat.mul_zero];omega
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_mul_of_pos_right m (by omega))
  have h₁ := hh 1
  have h₃ := hh 3
  have h₉ := Nat.mul_le_mul_left R (hh 9)
  have h₀ := comparison (m:=m) (R:=R) hf
  rw [Tier.weight,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc R]
  omega

end LangtonsAnt.Basin.Screen

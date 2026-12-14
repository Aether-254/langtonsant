import PeelLists
import PhaseEight

/-!
# Explicit temporal leakage for every finite list

Peeling to six or seven sites before applying the single-site line
saves substantial factors over peeling all the way to the empty list.
The number of pair removals k is arbitrary, including zero.
-/

namespace LangtonsAnt.RangePower.Root.Peel
open Phase (outside inside complement list_bound)
noncomputable section

variable {xs : List Point} {k m : Nat}

theorem empty_core (h : xs.length ≤ 2*k) (s : State) (n : Nat) :
    n+4 ≤ 3^k*(outside xs s n+4) := by
  obtain ⟨ys,_,hl,he⟩ := peel xs k
  have hy : ys=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst ys
  have hz : inside [] s n=0 :=
    Mouth.tally_empty (f:=fun p => p ∈ ([] : List Point)) (by simp) _ _
  have hu := complement [] s n
  have hv := he s n
  omega

theorem reduced (h : xs.length ≤ m+2*k) (s : State) (n : Nat) :
    42*n+168 ≤ m*(5*n+111) + 42*(3^k*(outside xs s n+4)) := by
  obtain ⟨ys,_,hl,he⟩ := peel xs k
  have hb := list_bound (A:=21) (B:=10) (K:=222) (s:=s) (n:=n)
    (fun p => by have := eight_ceiling s p n;omega) ys
  have ht := Nat.le_trans hb (Nat.mul_le_mul_right _ (show ys.length ≤ m by omega))
  rw [show 10*n+222 = 2*(5*n+111) by omega,
      show m*(2*(5*n+111))=2*(m*(5*n+111)) by ac_rfl] at ht
  have hu := complement ys s n
  have hv := he s n
  omega

theorem six_core (h : xs.length ≤ 6+2*k) (s : State) (n : Nat) :
    2*n ≤ 7*(3^k*(outside xs s n+4))+83 := by
  have := reduced h s n
  omega

theorem seven_core (h : xs.length ≤ 7+2*k) (s : State) (n : Nat) :
    n ≤ 6*(3^k*(outside xs s n+4))+87 := by
  have := reduced h s n
  omega

theorem at_nine (h : xs.length ≤ 9) (s : State) (n : Nat) :
    n ≤ 18*outside xs s n+159 := by
  have := seven_core (k:=1) h s n
  omega

theorem at_ten (h : xs.length ≤ 10) (s : State) (n : Nat) :
    2*n ≤ 63*outside xs s n+335 := by
  have := six_core (k:=2) h s n
  omega

theorem at_eleven (h : xs.length ≤ 11) (s : State) (n : Nat) :
    n ≤ 54*outside xs s n+303 := by
  have := seven_core (k:=2) h s n
  omega

theorem at_twelve (h : xs.length ≤ 12) (s : State) (n : Nat) :
    2*n ≤ 189*outside xs s n+839 := by
  have := six_core (k:=3) h s n
  omega

end
end LangtonsAnt.RangePower.Root.Peel

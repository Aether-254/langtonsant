import LoopMonitor

/-!
# Subtracting return-prefix observations

Monotone surplus transfers an affine bound on prefixes to a homogeneous
bound on the intervening block. A gap in return indices supplies a
lower bound for the center's occupation on the block.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count)
noncomputable section

variable {s : State} {p q : Point} {c L i j m n : Nat}

theorem splice (s : State) (p : Point) (h : m ≤ n) :
    visits s n p = visits s m p + count s m (n-m) p :=
  count_add s p m n h

theorem comparison (h : m ≤ n)
    (hn : visits s n p ≤ L * visits s n q)
    (he : L * visits s m q - visits s m p ≤ L * visits s n q - visits s n p) :
    count s m (n-m) p ≤ L * count s m (n-m) q := by
  rw [splice s q h,splice s p h,Nat.mul_add] at hn he
  omega

theorem budget (h : m ≤ n) (hn : c*n ≤ L*(visits s n p+1))
    (he : L*(visits s m p+1) - c*m ≤ L*(visits s n p+1) - c*n) :
    c*(n-m) ≤ L * count s m (n-m) p := by
  rw [splice s p h] at hn he
  simp only [Nat.mul_add] at hn he
  rw [Nat.mul_sub]
  omega

theorem clocks {f : Nat → Nat} (hg : ∀ k, f k < f (k+1)) (hi : i ≤ j) :
    f i + j ≤ f j + i := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he];exact Nat.le_refl _
    · have := ih (by omega);have := hg j;omega

theorem count_gap {N : Nat → Nat} (hn : ∀ k, N k < N (k+1))
    (hv : ∀ k, visits s (N k) p < visits s (N (k+1)) p) (hi : i+m < j) :
    N i < N j ∧ m < count s (N i) (N j-N i) p := by
  have h : N i < N j := by have := clocks hn (show i ≤ j by omega);omega
  have he := clocks (f:=fun k => visits s (N k) p) hv (show i ≤ j by omega)
  rw [splice s p (Nat.le_of_lt h)] at he
  exact ⟨h,by omega⟩

end
end LangtonsAnt.RangePower.Patch.Loop

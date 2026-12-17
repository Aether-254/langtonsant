import LanyardClear

/-!
# Sharper final accounting when cheap leaders are excluded

No settled triple is needed. Every complete non-singleton is
charged as a miss and the only possible unfinished debit is
one gap of at least 20 steps.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem Block.size (z : Block f r τ x N) (a : Prices f) (c : Clear τ N)
    (h : cut τ m≤N) : cut τ m≤m+misses τ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have v := cut_next τ m
    have l := ih (by omega)
    rw [misses]
    split
    next g =>
      have b := c.exact (by omega) g
      rw [cut,advance,ite_eq_left (by omega)]
      omega
    by_cases w : cut τ m+2≤N
    · have b : cut τ (m+1)≤cut τ m+2 := z.width a c w
      omega
    omega

theorem Block.final (z : Block f r τ x N) (a : Prices f) (c : Clear τ N)
    (h : Last τ N m) :
    N≤m+misses τ m+1 ∧ τ 0+28*N+2*misses τ m≤τ N+8 := by
  have b := z.billed a h.1
  have s := z.size a c h.1
  have w : N≤cut τ m+1 := by
    by_cases l : cut τ m+2≤N
    · exact False.elim (Nat.not_le_of_gt h.2 (Nat.le_trans (z.width a c l) l))
    omega
  refine ⟨by omega,?_⟩
  have l := h.1
  unfold pay at b
  by_cases y : cut τ m=N
  · rw [y] at b;omega
  have t := c (cut τ m) (by omega)
  rw [show cut τ m+1=N by omega] at t
  omega

#print axioms Block.size
#print axioms Block.final
end LangtonsAnt.Pigment.Lanyard

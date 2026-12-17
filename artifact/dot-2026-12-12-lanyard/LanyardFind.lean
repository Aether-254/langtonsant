import LanyardMiss

/-!
# A quantitative stretch from the number of misses

At least one in every family of Q+1 disjoint L-block windows
has no miss if the whole prefix contains at most Q misses.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

theorem Tile.length (a : Tile τ i) : advance τ i≤i+2 := by
  unfold advance
  split
  · omega
  split
  · omega
  rcases a with y|⟨w,g⟩|⟨w,g⟩ <;> omega

theorem cut_budget (τ : Nat → Nat) (j : Nat) : cut τ j≤2*j+misses τ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [cut,misses]
    split
    next h => have w := h.length;omega
    have w := step τ (cut τ j);omega

theorem find {L Q : Nat} (b : misses τ m≤Q) (n : (Q+1)*L≤m) :
    ∃ j, j+L≤m ∧ Stretch τ j L := by
  apply Classical.byContradiction
  intro h
  have grow (k : Nat) (l : k*L≤m) : k≤misses τ (k*L) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Nat.succ_mul] at l ⊢
      have u := miss_mono τ (show k*L≤k*L+L by omega)
      have y := ih (by omega)
      have v : misses τ (k*L) ≠ misses τ (k*L+L) :=
        fun e => h ⟨k*L,l,same_count e⟩
      omega
  have z := Nat.le_trans (grow _ n) (miss_mono τ n)
  omega

#print axioms Tile.length
#print axioms cut_budget
#print axioms find
end LangtonsAnt.Pigment.Lanyard

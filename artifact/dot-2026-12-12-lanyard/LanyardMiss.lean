import LanyardCuts

/-!
# Counting exceptional complete blocks

The first m blocks cover record indices 0 up to cut m.
A miss is one whole greedy block that is not an exact tile.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

instance (τ : Nat → Nat) (i : Nat) : Decidable (Tile τ i) := by
  unfold Tile;infer_instance

def misses (τ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => misses τ n + if Tile τ (cut τ n) then 0 else 1

def Stretch (τ : Nat → Nat) (j L : Nat) : Prop :=
  ∀ k, j≤k → k<j+L → Tile τ (cut τ k)

theorem cut_next (τ : Nat → Nat) (i : Nat) :
    cut τ i<cut τ (i+1) ∧ cut τ (i+1)≤cut τ i+3 := step τ _

theorem cut_mono (τ : Nat → Nat) (l : i≤j) : cut τ i≤cut τ j := by
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  clear l
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (cut_next τ _).1)

theorem cut_bound (τ : Nat → Nat) (j : Nat) : cut τ j≤3*j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => have k := cut_next τ j;omega

theorem miss_mono (τ : Nat → Nat) (l : i≤j) : misses τ i≤misses τ j := by
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  clear l
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem same_count (h : misses τ j=misses τ (j+n)) : Stretch τ j n := by
  intro k a b
  have s := miss_mono τ a
  have t := miss_mono τ (show k+1≤j+n by omega)
  rw [misses] at t
  split at t
  · assumption
  omega

#print axioms cut_next
#print axioms cut_mono
#print axioms cut_bound
#print axioms miss_mono
#print axioms same_count
end LangtonsAnt.Pigment.Lanyard

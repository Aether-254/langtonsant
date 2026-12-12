import HammingOne

/-!
# Uniform escape in density from every bounded Hamming neighborhood

For every radius k, the upper Banach density of times when the board is
within k changes of a fixed reference board is zero. Both the seed and
reference may be infinite. The additive loss is explicit and independent
of them; the reference may even be chosen separately for each window.
-/
namespace LangtonsAnt.Hamming

/-- Convert a length-L estimate, uniform in starting state, into a
bound for arbitrary windows. -/
theorem every_block {P : State → Prop} {D L : Nat} (hL : 0 < L)
    (hb : ∀ s : State, D * count P s L ≤ L) (s : State) (n : Nat) :
    D * count P s n ≤ n + D*L := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h : n < L
    · have := Nat.mul_le_mul_left D (Nat.le_trans (count_le P s n) (Nat.le_of_lt h))
      omega
    · have ht := ih (n-L) (by omega) (run s L)
      have hm : count P s n = count P s L + count P (run s L) (n-L) := by
        rw [← count_add,Nat.add_sub_of_le (by omega)]
      rw [hm,Nat.mul_add]
      have := hb s
      omega

/-- For fixed k this is a polynomial in D, defined by a deliberately
coarse recurrence. -/
def loss : Nat → Nat → Nat
  | 0, D => D
  | 1, D => 3*D
  | k+2, D =>
    let L := loss (k+1) (2*D)+1
    D*(localBound (k+2) L + L)

theorem ball_count (k D : Nat) (c : Board) (s : State) (n : Nat) :
    D * count (Ball c k) s n ≤ n + loss k D := by
  induction k generalizing D c s n with
  | zero =>
    rw [loss]
    have := Nat.mul_le_mul_left D (at_most_once c s n)
    omega
  | succ k ih =>
    cases k with
    | zero =>
      change D * count (Ball c 1) s n ≤ n + 3*D
      have := Nat.mul_le_mul_left D (one_three c s n)
      omega
    | succ k =>
      let L := loss (k+1) (2*D)+1
      have hb (u : State) : D * count (Remote c (k+2) L) u L ≤ L := by
        obtain ⟨b,hh⟩ := remote_block c (k+1) L u
        have hm := Nat.mul_le_mul_left D hh
        have ht := ih (2*D) b u L
        rw [Nat.mul_assoc] at ht
        change D * count (Remote c (k+2) L) u L ≤ D * count (Ball b (k+1)) u L at hm
        dsimp only [L] at ht hm ⊢
        omega
      have hr := every_block (by dsimp only [L];omega) hb s n
      have hl := Nat.mul_le_mul_left D (local_count c (k+2) L s n)
      rw [count_split c (k+2) L,Nat.mul_add]
      change _ ≤ n + D*(localBound (k+2) L + L)
      rw [Nat.mul_add D (localBound _ _)]
      omega

/-- The cutoff is independent of the seed, starting time and center. -/
theorem ball_sparse (k D : Nat) (c : Board) (s : State) (T n : Nat)
    (hn : loss k (2*D) ≤ n) :
    D * count (Ball c k) (run s T) n ≤ n := by
  have ht := ball_count k (2*D) c (run s T) n
  rw [Nat.mul_assoc] at ht
  omega

theorem low_sparse (k D : Nat) (s : State) (T n : Nat) (hn : loss k (2*D) ≤ n) :
    D * count (fun u => LowBlack.Few u k) (run s T) n ≤ n := by
  have he : Ball (fun _ => false) k = (fun u => LowBlack.Few u k) :=
    funext (fun u => propext (white_ball k u))
  rw [← he]
  exact ball_sparse _ _ _ _ _ _ hn

/-- A statement solely about a list of distinct sampled times, without
using the noncomputable counting function. -/
theorem low_samples (k D : Nat) (s : State) (T n : Nat) (hn : loss k (2*D) ≤ n)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ j ∈ ts, j < n ∧ LowBlack.Few (run s (T+j)) k) :
    D * ts.length ≤ n := by
  apply Nat.le_trans _ (low_sparse k D s T n hn)
  apply Nat.mul_le_mul_left
  apply hd.length_le_of_subset
  intro j hj
  apply mem_slots.mpr
  simpa only [run_add] using ht j hj

end LangtonsAnt.Hamming

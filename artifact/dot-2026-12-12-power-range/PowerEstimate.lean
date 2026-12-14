import PowerLadder

/-!
# Explicit uniform bounds in terms of the number of distinct sites
-/

namespace LangtonsAnt.RangePower
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

def peak (L S T : Nat) :=
  base L (S*2^S) * (16*L)^(8*2^S*(3*T/(S*2^S)+1)) * 4^(2*T/L)

theorem peak_bound (s : State) (n : Nat) (p : Point) {L S : Nat}
    (hL : 0 < L) (hS : 0 < S) : visits s n p ≤ peak L S (rangeSize s n) := by
  apply Nat.le_of_not_gt
  intro h
  let m := 3*rangeSize s n/(S*2^S)+1
  have hv : 0 < visits s n p := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hd := depth_le hv L
  have he : 2*(4*2^S*m) = 8*2^S*m := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have hl : base L (S*2^S)*(16*L)^(2*(4*2^S*m))*4^depth s n L p < visits s n p := by
    rw [he]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hd)) h
  exact no_rich hS extent_pair (ladder_of_visits hL _ hl)

/-- L and S are arbitrary positive integers, not functions of the board. -/
theorem duration (s : State) (n : Nat) {L S : Nat} (hL : 0 < L) (hS : 0 < S) :
    n ≤ rangeSize s n * peak L S (rangeSize s n) :=
  total_visits (fun p => peak_bound s n p hL hS)

end
end LangtonsAnt.RangePower

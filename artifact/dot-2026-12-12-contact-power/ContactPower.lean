import ContactBound
import ScalePower

/-!
# Power bounds from contact clocks

Valid along any run on any initial board, centered at any fixed board.
The corollaries for k = 4,5,6 improve the power exponents, not the
small-n constants, of their counterparts in Hamming.Scales.
-/
namespace LangtonsAnt.Hamming.Contact

theorem ball_power (k : Nat) (c : Board) (s : State) (n : Nat) :
    (count (Ball c k) s n)^degree k ≤ (3*coeff k)^degree k * n^(degree k-1) :=
  Scales.power_of_bound (degree_pos k) (count_le _ _ _) (fun D hD => ball_bound k D hD c s n)

theorem sample_power (k : Nat) (c : Board) (s : State) (T n : Nat)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ i ∈ ts, i < n ∧ Ball c k (run s (T+i))) :
    ts.length^degree k ≤ (3*coeff k)^degree k * n^(degree k-1) := by
  refine Nat.le_trans (Nat.pow_le_pow_left ?_ _) (ball_power k c (run s T) n)
  apply hd.length_le_of_subset
  intro i hi
  apply mem_slots.mpr
  simpa only [run_add] using ht i hi

theorem low_power (k : Nat) (s : State) (T n : Nat)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ i ∈ ts, i < n ∧ LowBlack.Few (run s (T+i)) k) :
    ts.length^degree k ≤ (3*coeff k)^degree k * n^(degree k-1) :=
  sample_power k (fun _ => false) s T n hd
    (fun i hi => ⟨(ht i hi).1,(white_ball k _).mpr (ht i hi).2⟩)

theorem radius_four (c : Board) (s : State) (n : Nat) :
    (count (Ball c 4) s n)^2 ≤ 216615180^2 * n^1 := ball_power 4 c s n

theorem radius_five (c : Board) (s : State) (n : Nat) :
    (count (Ball c 5) s n)^3 ≤ 2166151800^3 * n^2 := ball_power 5 c s n

theorem radius_six (c : Board) (s : State) (n : Nat) :
    (count (Ball c 6) s n)^4 ≤ 25993821600^4 * n^3 := ball_power 6 c s n

theorem radius_seven (c : Board) (s : State) (n : Nat) :
    (count (Ball c 7) s n)^5 ≤ 363913502400^5 * n^4 := ball_power 7 c s n

theorem radius_eight (c : Board) (s : State) (n : Nat) :
    (count (Ball c 8) s n)^7 ≤ 5822616038400^7 * n^6 := ball_power 8 c s n

end LangtonsAnt.Hamming.Contact

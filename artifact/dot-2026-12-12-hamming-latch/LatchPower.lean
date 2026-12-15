import LatchScale
import ScalePower
import RailSeven

/-!
# Power bounds with the improved recurrence

Degree is one up through radius seven, then two through nine
at radii eight through fifteen. Constants here are conservative,
not estimates of the optimal hit counts.
-/
namespace LangtonsAnt.Hamming.Latch

theorem ball_power (A : Base) (k : Nat) (c : Board) (s : State) (n : Nat) :
    (count (Ball c k) s n)^degree A.radius k ≤ (3*coeff A k)^degree A.radius k * n^(degree A.radius k-1) :=
  Scales.power_of_bound (degree_pos A.radius k) (count_le _ _ _) (fun D hD => ball_bound A k D hD c s n)

theorem sample_power (A : Base) (k : Nat) (c : Board) (s : State) (T n : Nat)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ i ∈ ts, i < n ∧ Ball c k (run s (T+i))) :
    ts.length^degree A.radius k ≤ (3*coeff A k)^degree A.radius k * n^(degree A.radius k-1) := by
  refine Nat.le_trans (Nat.pow_le_pow_left ?_ _) (ball_power A k c (run s T) n)
  apply hd.length_le_of_subset
  intro i hi
  apply mem_slots.mpr
  simpa only [run_add] using ht i hi

theorem low_power (A : Base) (k : Nat) (s : State) (T n : Nat)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ i ∈ ts, i < n ∧ LowBlack.Few (run s (T+i)) k) :
    ts.length^degree A.radius k ≤ (3*coeff A k)^degree A.radius k * n^(degree A.radius k-1) :=
  sample_power A k (fun _ => false) s T n hd
    (fun i hi => ⟨(ht i hi).1,(white_ball k _).mpr (ht i hi).2⟩)

theorem initial_degrees {r j : Nat} (hj : j ≤ r+1) : degree r (j+r) = j+1 := by
  induction j with
  | zero => exact degree_small (by omega)
  | succ j ih =>
    rw [show j.succ+r=j+r+1 by omega,degree_step,degree_small (show j ≤ r by omega),ih (by omega)]

def seed : Base := ⟨7,7189549636383720,by decide,by decide,seven_bound⟩

theorem seven_power (k : Nat) (c : Board) (s : State) (n : Nat) :
    (count (Ball c k) s n)^degree 7 k ≤ (3*coeff seed k)^degree 7 k * n^(degree 7 k-1) :=
  ball_power seed k c s n

theorem first_steps (j : Nat) (hj : j ≤ 8) (c : Board) (s : State) (n : Nat) :
    (count (Ball c (j+7)) s n)^(j+1) ≤ (3*coeff seed (j+7))^(j+1) * n^j := by
  have h := seven_power (j+7) c s n
  rw [initial_degrees (r:=7) hj] at h
  exact h

end LangtonsAnt.Hamming.Latch

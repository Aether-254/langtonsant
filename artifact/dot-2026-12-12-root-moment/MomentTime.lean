import MomentGrowth

/-!
# Recurrence and temporal sparsity criteria

An exponential sum bounded per visit precludes recurrence.
An exponential sum bounded per time forces vanishing frequency
over the given family of windows, without a transience claim.
-/

namespace LangtonsAnt.RangePower.Root.Shift.Return
open DiagonalStrip (visitTimes)
open Occupation (Vanishes)

def cost (s : State) (p : Point) (n : Nat) := moment (gaps (visitTimes s p n))

variable {s : State} {p : Point} {n A L : Nat} {F : Nat → Nat → Prop}

theorem late_cost (h : Recurrent (fun t => (run s t).pos) p) (A : Nat) :
    ∃ N, ∀ n≥N, A*visits s n p < cost s p n := by
  obtain ⟨T,m,hT,hm⟩ := Patch.prefix_iff.mpr h (9^(A+1))
  change T=0 at hT
  rw [hT,run_zero] at hm
  refine ⟨m,?_⟩
  intro n hn
  have ht := split s p m (n-m)
  rw [Nat.add_sub_of_le hn] at ht
  exact unbounded s p n A (by omega)

theorem recurrence :
    Recurrent (fun t => (run s t).pos) p ↔
      ∀ A, ∃ N, ∀ n≥N, A*visits s n p < cost s p n := by
  refine ⟨late_cost,?_⟩
  intro h
  apply Classical.byContradiction
  intro hn
  unfold Recurrent at hn
  simp only [Classical.not_forall,not_exists,not_and] at hn
  obtain ⟨m,hm⟩ := hn
  have fixed (k : Nat) : visitTimes s p (m+k) = visitTimes s p m := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hu := hm (m+k) (Nat.le_add_right _ _)
      rw [←Nat.add_assoc,visitTimes,List.range_succ,List.filter_append]
      simpa only [visitTimes,List.filter_cons,decide_eq_true_eq,hu,↓reduceIte,List.filter_nil,
        List.append_nil] using ih
  obtain ⟨N,hN⟩ := h (cost s p m)
  have ht := hN (m+N) (by omega)
  unfold visits cost at ht
  rw [fixed] at ht
  cases he : visitTimes s p m with
  | nil => simp [he,gaps,moment] at ht
  | cons i xs =>
    rw [he] at ht
    exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_right _ (by simp)) ht

theorem frequency (hm : cost s p n ≤ A*n) (hn : L*9^(A*L/4+1) ≤ n) :
    L*visits s n p ≤ n := by
  let k := A*L/4+1
  by_cases hv : 9^k ≤ visits s n p
  · have ht : (4*k+3)*visits s n p < cost s p n :=
      (full s p n).diverges (by unfold k;omega) hv
    have hu : A*(L*visits s n p) < A*n := by
      rw [←Nat.mul_assoc]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold k;omega : A*L≤4*k+3))
        (Nat.lt_of_lt_of_le ht hm)
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hu)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge hv)) hn

theorem vanishes (hm : ∀ T n, F T n → cost (run s T) p n ≤ A*n) : Vanishes F s p := by
  intro L
  exact ⟨L*9^(A*L/4+1),fun T n hn hF => frequency (hm T n hF) hn⟩

end LangtonsAnt.RangePower.Root.Shift.Return

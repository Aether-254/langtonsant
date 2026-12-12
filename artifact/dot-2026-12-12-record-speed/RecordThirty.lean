import RecordTriple
import RecordSpeed

/-!
# Finite-support speed and period consequences

No period is assumed in the first three results. The constants 30 and 4
come from a kernel-checked search over arbitrary completions of the board
at a north-facing record entry. The rate is amortized: an individual
pair of levels can be crossed in less than 30 steps.
-/
namespace LangtonsAnt

namespace RecordFront

theorem thirty : Valid 30 4 (2^494) 0 := by
  rw [show (2:Nat)^494 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel]
  exact front

theorem four_pair_delay {s : State} (hs : Launch s) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧ ∀ n : Nat, weight s.pos + 2 * (k:Int) ≤
      weight (run s n).pos → 30*k ≤ n :=
  launch_delay thirty hs

/-- In any initially white forward half-plane beyond the start, the
position can exceed the boundary by at most 10 + n/15. -/
theorem white_half_plane_bound {s : State} {B : Int}
    (hp : weight s.pos ≤ B) (hw : ∀ p, B < weight p → s.board p = false) (n : Nat) :
    15 * (weight (run s n).pos - B - 10) ≤ (n : Int) :=
  half_plane_speed (a := 15) thirty hp hw n

theorem finite_support_speed_limit {s : State} (hf : FiniteSupport s.board) :
    ∃ C : Int, ∀ n : Nat, 15 * (driftL1 (run s n).pos : Int) ≤ (n:Int) + C :=
  finite_support_cone (a := 15) thirty hf

end RecordFront

/-- No diagonal or minimal-period assumption. -/
theorem HighwayFrom.fifteen_mul_driftL1_le {s : State} {T P : Nat} {v : Point}
    (hh : HighwayFrom s T P v) (hf : FiniteSupport s.board) :
    15 * driftL1 v ≤ P :=
  RecordFront.highway_speed (a := 15) RecordFront.thirty hf hh

theorem ConsistentWord.fifteen_mul_driftL1_le {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hP : 0 < P) :
    15 * driftL1 (wordDrift P w) ≤ P :=
  (h.realization_highway hP).fifteen_mul_driftL1_le (wordRealization_finite P w)

/-- In particular, the previously unsearched m=3, P=34 candidate as
well as all periods below 90 for this multiplier are impossible. -/
theorem ConsistentWord.thirty_mul_diagonal_le {P : Nat} {w : Nat → Bool}
    {m : Nat} (h : ConsistentWord P w) (hP : 0 < P)
    (hx : (wordDrift P w).1.natAbs = m) (hy : (wordDrift P w).2.natAbs = m) :
    30 * m ≤ P := by
  have hv := h.fifteen_mul_driftL1_le hP
  unfold driftL1 at hv
  omega

theorem HighwayFrom.diagonal_le_three_of_le_104 {s : State} {T P m : Nat}
    {v : Point} (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hx : v.1.natAbs = m) (hy : v.2.natAbs = m) (hP : P ≤ 104) :
    m ≤ 3 := by
  have hv := h.fifteen_mul_driftL1_le hf
  unfold driftL1 at hv
  omega


namespace RecordFront

/-- A heading-corrected horizontal coordinate is the time modulo four. -/
def tick (s : State) := 2*s.pos.1 - (if s.dir.horizontal then (1:Int) else 0)

theorem tick_step (s : State) : (tick (step s) - tick s - 1) % 4 = 0 := by
  obtain ⟨b,p,d⟩ := s
  cases d <;> cases h : b p <;>
    simp [step, tick, h, turn, Direction.left, Direction.right, Direction.horizontal, move] <;>
    omega

theorem tick_run (s : State) (n : Nat) :
    (tick (run s n) - tick s - (n:Int)) % 4 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [run_succ]
    have := tick_step (run s n)
    omega

end RecordFront

theorem HighwayFrom.x_clock {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) : (2*v.1 - (P:Int)) % 4 = 0 := by
  have ht := RecordFront.tick_run (run s T) P
  rw [← run_add] at ht
  unfold RecordFront.tick at ht
  rw [(h T (by omega)).1, (h T (by omega)).2] at ht
  dsimp only at ht
  omega

theorem HighwayFrom.diagonal_at_104 {s : State} {T : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hf : FiniteSupport s.board)
    (hd : v.1.natAbs = v.2.natAbs) : DiagonalDrift v := by
  have hu := h.diagonal_le_three_of_le_104 hf hd rfl (by decide)
  have hc := h.x_clock
  have hn := h.drift_ne_zero (by decide)
  have hp : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_cases hx : v.1 = 0
    · exact .inr (fun hy => hn (Prod.ext hx hy))
    · exact .inl hx
  unfold DiagonalDrift
  omega

theorem HighwayFrom.three_small_periods {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hx : v.1.natAbs = 3) (hy : v.2.natAbs = 3) (hP : P ≤ 104) :
    P = 90 ∨ P = 94 ∨ P = 98 ∨ P = 102 := by
  have hc := h.x_clock
  have hv := h.fifteen_mul_driftL1_le hf
  unfold driftL1 at hv
  omega

end LangtonsAnt


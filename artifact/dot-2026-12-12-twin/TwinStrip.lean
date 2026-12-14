import TwinTransfer

/-! # Counts and proper-prefix clock interfaces for a compressed wall -/
namespace LangtonsAnt.RankPorts.TwinWall.Word
open TwoCellDiagonal

variable (w : Word)

def strip (s : Bool) (d : Nat) := w.row s (w.layerAt s d)

def front (s : Bool) (d : Nat) := ports true (w.strip s d)

def cross (s : Bool) (d : Nat) := flow (ports false (w.strip s d)) false

theorem span_even : w.span % 2 = 0 := by
  have := w.span_cast
  have ht := TwoCellDiagonal.topLayer_odd w.ok w.drift
  have hb := TwoCellDiagonal.botLayer_odd w.ok w.drift
  omega

theorem layerAt_parity (s : Bool) (d : Nat) : parity (w.layerAt s d) = odd d := by
  have ht := TwoCellDiagonal.topLayer_odd w.ok w.drift
  have hb := TwoCellDiagonal.botLayer_odd w.ok w.drift
  cases s <;> simp [layerAt, parity, odd] <;> omega

theorem layerAt_next (s : Bool) (d : Nat) :
    w.layerAt s (d+1) = w.layerAt s d - sign s := by
  cases s <;> simp [layerAt, sign] <;> omega

theorem active_layer {s : Bool} (hs : s = w.side) {d : Nat} (hd : d < w.depth) :
    w.active (w.layerAt s d) := by
  subst s
  cases hx : w.side <;> simp [active,delta,layerAt,hx] <;> omega

theorem strip_legal (ht : w.Trimmed) {s : Bool} (hs : s = w.side)
    {d : Nat} (hd : d < w.depth) : Legal (odd d) (w.strip s d) := by
  rw [← w.layerAt_parity s d]
  exact w.legal ht s _ (w.active_layer hs hd)

theorem front_zero (s : Bool) : w.front s 0 = (fun _ _ => []) := by
  let t := w.layerAt s 0 + sign s
  have he (r : Bool) : classMult w.P w.read t r = 0 := by
    unfold t
    cases s
    · apply classMult_eq_zero_of_lt_bot
      simp [layerAt, sign]; omega
    · apply classMult_eq_zero_of_gt_top
      simp [layerAt, sign]; omega
  funext a r
  apply List.eq_nil_of_length_eq_zero
  have h := w.counts s t a r
  rw [show t - sign s = w.layerAt s 0 by unfold t; omega] at h
  change (w.pins s (w.layerAt s 0) a r).length = _
  rw [h]
  simp [ports, port, row, rankedClassPhases, he]

theorem front_step_flow (s : Bool) (d : Nat) (a : Bool) :
    flow (w.front s (d+1)) a = flow (ports false (w.strip s d)) (!a) := by
  change flow (w.pins s (w.layerAt s (d+1))) a = _
  rw [layerAt_next, flow, w.counts, w.counts]
  unfold flow strip
  cases a <;> cases parity (w.layerAt s d) <;> simp [previousLane, Nat.add_comm]

theorem front_step {s : Bool} (hs : s = w.side) {d : Nat} (hd : d+1 < w.depth) :
    w.front s (d+1) = w.horizon.send s (odd d) (ports false (w.strip s d)) := by
  have h := w.active_layer hs hd
  rw [layerAt_next] at h
  unfold front strip
  rw [layerAt_next, ← w.layerAt_parity s d]
  exact w.step s _ (w.active_layer hs (by omega : d < w.depth)) h

theorem front_equal (s : Bool) (d : Nat) :
    flow (w.front s d) true = flow (w.front s d) false := by
  induction d with
  | zero => rw [front_zero]; rfl
  | succ d ih =>
    rw [front_step_flow, front_step_flow]
    have ha := flow_sum (w.strip s d) false
    have hb := flow_sum (w.strip s d) true
    unfold front at ih
    simp only [Bool.not_true, Bool.not_false]
    omega

theorem front_flow (s : Bool) (d : Nat) (a : Bool) :
    flow (w.front s (d+1)) a = w.cross s d := by
  cases a
  · rw [← front_equal, front_step_flow]; rfl
  · rw [front_step_flow]; rfl

theorem opposite_front (s : Bool) {d n : Nat} (h : d + n = w.span) :
    ports false (w.strip s d) = w.front (!s) n := by
  have he : w.layerAt s d = w.layerAt (!s) n := by
    have := w.span_cast
    cases s <;> simp [layerAt] <;> omega
  rw [strip, opposite, he]
  rfl

theorem cross_opposite (s : Bool) {d n : Nat} (h : d + n + 1 = w.span) :
    w.cross s d = w.cross (!s) n := by
  rw [cross, w.opposite_front s (show d + (n+1) = w.span by omega), front_flow]

def isCross (s : Bool) (d i : Nat) : Bool :=
  (beta w.read i != s) && decide (layer (wordPos w.read i) = w.layerAt s d)

private theorem cross_lane (s : Bool) (d : Nat) (r : Bool) :
    ((ports false (w.strip s d)) false r).length =
      (List.range w.P).countP (fun i => w.isCross s d i && lane (wordPos w.read i) == r) := by
  simp only [ports, strip, port, row, List.length_map, List.filter_map,
    ← List.countP_eq_length_filter]
  rw [(w.ranked_perm (w.layerAt s d) r).countP_congr (p' := fun i => beta w.read i != s)
    (by intro i _; simp [event]; cases beta w.read i <;> cases s <;> rfl)]
  rw [classPhases2, Drift.classPhases, List.countP_filter]
  apply List.countP_congr
  intro i hi
  simp [sameClass_two_negTwo_classRep, isCross, and_assoc]

theorem cross_count (s : Bool) (d : Nat) :
    w.cross s d = (List.range w.P).countP (w.isCross s d) := by
  rw [cross, flow, cross_lane, cross_lane]
  symm
  apply split_count
  intro i _
  cases w.isCross s d i <;> cases lane (wordPos w.read i) <;> rfl

theorem cross_pos (s : Bool) {d : Nat} (hd : d < w.span) : 0 < w.cross s d := by
  rw [cross_count]
  by_cases hz : (List.range w.P).countP (w.isCross s d) = 0
  · have hx := List.countP_eq_zero.mp hz
    have mono (i j : Nat) (hij : i ≤ j) (hj : j ≤ w.P)
        (ha : w.height s i ≤ d) : w.height s j ≤ d := by
      induction j with
      | zero => exact (show i = 0 by omega) ▸ ha
      | succ j ih =>
        by_cases h : i = j + 1
        · exact h ▸ ha
        have hj' := ih (by omega) (by omega)
        have hn := hx j (List.mem_range.mpr (by omega))
        rw [height_step]
        split
        next h =>
          have hne : w.height s j ≠ d := by
            intro e
            exact hn (Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true ((w.height_eq _ _ _).mp e)⟩)
          omega
        next => omega
    obtain ⟨i, hi, hti⟩ := exists_topLayer_phase (w := w.read) (P := w.P) w.pos
    obtain ⟨j, hj, htj⟩ := exists_botLayer_phase (w := w.read) (P := w.P) w.pos
    have hc := w.span_cast
    have he := w.height_last s
    cases s
    · have ha := mono j w.P (by omega) (Nat.le_refl _) (by simp [height,heightAt, htj])
      have hb := mono 0 i (by omega) (by omega) (by omega)
      simp [height,heightAt, hti] at hb
      omega
    · have ha := mono i w.P (by omega) (Nat.le_refl _) (by simp [height,heightAt, hti])
      have hb := mono 0 j (by omega) (by omega) (by omega)
      simp [height,heightAt, htj] at hb
      omega
  · omega

theorem strip_small (ht : w.Trimmed) (s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.strip s d b, Small e.time := by
  intro b e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact w.clock_small ht i

theorem far_flow (s : Bool) (d : Nat) (a : Bool) :
    flow (ports false (w.strip s d)) a = w.cross s d := by
  have h := w.front_flow s d (!a)
  rw [w.front_step_flow, Bool.not_not] at h
  exact h

end LangtonsAnt.RankPorts.TwinWall.Word

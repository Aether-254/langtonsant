import RankedTransfer

/-!
# Finite strip and its two sequences of interfaces

Both scans start at an empty boundary. Each internal cut carries the
same positive number of crossings in both directions. No assumption
on the width or on connectivity of the quotient graph is needed.
-/

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

def odd (d : Nat) := decide (d % 2 = 1)

def flow (f : Ports α) (a : Bool) : Nat := (f a false).length + (f a true).length

theorem flow_transfer (s p : Bool) (f : Ports Int) (a : Bool) :
    flow (transfer s p f) a = flow f (!a) := by
  cases a <;> cases p <;> simp [flow, transfer, previousLane, Nat.add_comm]

theorem port_sum (xs : List (Event α)) (a : Bool) :
    (port true a xs).length + (port false a xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [port, List.length_map, List.filter_cons, List.length_cons] at ih ⊢
    cases h : (if a then e.enters else e.exits) <;> simp at ih ⊢ <;> omega

theorem flow_sum (r : Row α) (a : Bool) :
    flow (ports true r) a + flow (ports false r) a = (r false).length + (r true).length := by
  unfold flow ports
  have ha := port_sum (r false) a
  have hb := port_sum (r true) a
  omega

theorem split_count {l : List α} {p q r : α → Bool}
    (h : ∀ a ∈ l, (if p a then 1 else 0 : Nat) =
      (if q a then 1 else 0) + (if r a then 1 else 0)) :
    l.countP p = l.countP q + l.countP r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    have he := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    omega

namespace Word104

variable (w : Word104)

def span := (layerWidth 104 w.read).toNat

def layerAt (s : Bool) (d : Nat) : Int :=
  if s then topLayer 104 w.read - d else botLayer 104 w.read + d

def strip (s : Bool) (d : Nat) := w.row s (w.layerAt s d)

def front (s : Bool) (d : Nat) := ports true (w.strip s d)

def cross (s : Bool) (d : Nat) := flow (ports false (w.strip s d)) false

theorem span_cast : (w.span : Int) = topLayer 104 w.read - botLayer 104 w.read := by
  have := botLayer_le_topLayer (w := w.read) (P := 104) (by decide)
  unfold span layerWidth
  omega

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

theorem strip_legal (s : Bool) (d : Nat) : Legal (odd d) (w.strip s d) := by
  rw [← w.layerAt_parity s d]
  exact w.legal s _

theorem front_zero (s : Bool) : w.front s 0 = (fun _ _ => []) := by
  let t := w.layerAt s 0 + sign s
  have he (r : Bool) : classMult 104 w.read t r = 0 := by
    unfold t
    cases s
    · apply classMult_eq_zero_of_lt_bot
      simp [layerAt, sign]; omega
    · apply classMult_eq_zero_of_gt_top
      simp [layerAt, sign]; omega
  have h := w.step s t
  rw [show t - sign s = w.layerAt s 0 by unfold t; omega] at h
  change w.pins s (w.layerAt s 0) = _
  rw [h]
  funext a r
  simp [transfer, ports, port, row, rankedClassPhases, he]

theorem front_step (s : Bool) (d : Nat) :
    w.front s (d+1) = transfer s (odd d) (ports false (w.strip s d)) := by
  unfold front strip
  rw [layerAt_next, ← w.layerAt_parity s d]
  exact w.step s _

theorem front_equal (s : Bool) (d : Nat) :
    flow (w.front s d) true = flow (w.front s d) false := by
  induction d with
  | zero => rw [front_zero]; rfl
  | succ d ih =>
    rw [front_step, flow_transfer, flow_transfer]
    have ha := flow_sum (w.strip s d) false
    have hb := flow_sum (w.strip s d) true
    unfold front at ih
    simp only [Bool.not_true, Bool.not_false]
    omega

theorem front_flow (s : Bool) (d : Nat) (a : Bool) :
    flow (w.front s (d+1)) a = w.cross s d := by
  cases a
  · rw [← front_equal, front_step, flow_transfer]; rfl
  · rw [front_step, flow_transfer]; rfl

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
      (List.range 104).countP (fun i => w.isCross s d i && lane (wordPos w.read i) == r) := by
  simp only [ports, strip, port, row, List.length_map, List.filter_map,
    ← List.countP_eq_length_filter]
  rw [(w.ranked_perm (w.layerAt s d) r).countP_congr (p' := fun i => beta w.read i != s)
    (by intro i _; simp [event]; cases beta w.read i <;> cases s <;> rfl)]
  rw [classPhases2, Drift.classPhases, List.countP_filter]
  apply List.countP_congr
  intro i hi
  simp [sameClass_two_negTwo_classRep, isCross, and_assoc]

theorem cross_count (s : Bool) (d : Nat) :
    w.cross s d = (List.range 104).countP (w.isCross s d) := by
  rw [cross, flow, cross_lane, cross_lane]
  symm
  apply split_count
  intro i _
  cases w.isCross s d i <;> cases lane (wordPos w.read i) <;> rfl

def height (s : Bool) (i : Nat) : Int :=
  if s then topLayer 104 w.read - layer (wordPos w.read i)
    else layer (wordPos w.read i) - botLayer 104 w.read

theorem height_eq (s : Bool) (d i : Nat) :
    w.height s i = d ↔ layer (wordPos w.read i) = w.layerAt s d := by
  cases s <;> simp [height, layerAt] <;> omega

theorem height_bounds (s : Bool) {i : Nat} (hi : i < 104) :
    0 ≤ w.height s i ∧ w.height s i ≤ (w.span : Int) := by
  have := w.span_cast
  have ha := botLayer_le_layer (w := w.read) hi
  have hb := layer_le_topLayer (w := w.read) hi
  cases s <;> simp [height] <;> omega

theorem height_step (s : Bool) (i : Nat) :
    w.height s (i+1) = w.height s i + (if beta w.read i != s then 1 else -1) := by
  cases s <;> cases hd : outDir w.read i <;>
    simp [height, beta, layer_wordPos_succ, hd, layerDelta] <;> omega

theorem height_last (s : Bool) : w.height s 104 = w.height s 0 := by
  have hd : wordPos w.read 104 = (2,-2) := w.drift
  have hz : wordPos w.read 0 = (0,0) := rfl
  rw [height, height, hd, hz]
  rfl

theorem cross_pos (s : Bool) {d : Nat} (hd : d < w.span) : 0 < w.cross s d := by
  rw [cross_count]
  by_cases hz : (List.range 104).countP (w.isCross s d) = 0
  · have hx := List.countP_eq_zero.mp hz
    have mono (i j : Nat) (hij : i ≤ j) (hj : j ≤ 104)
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
    obtain ⟨i, hi, hti⟩ := exists_topLayer_phase (w := w.read) (P := 104) (by decide)
    obtain ⟨j, hj, htj⟩ := exists_botLayer_phase (w := w.read) (P := 104) (by decide)
    have hc := w.span_cast
    have he := w.height_last s
    cases s
    · have ha := mono j 104 (by omega) (by decide) (by simp [height, htj])
      have hb := mono 0 i (by omega) (by omega) (by omega)
      simp [height, hti] at hb
      omega
    · have ha := mono i 104 (by omega) (by decide) (by simp [height, hti])
      have hb := mono 0 j (by omega) (by omega) (by omega)
      simp [height, htj] at hb
      omega
  · omega

end Word104
end LangtonsAnt.RankPorts

import TriadTransfer

/-! # Counts and proper-prefix clock interfaces for padded periods -/
namespace LangtonsAnt.RankPorts.Triad

def flow (f : Ports α) (a : Bool) := (f a .red).length + (f a .blue).length + (f a .gold).length

theorem flow_sum (r : Row α) (a : Bool) :
    flow (ports true r) a + flow (ports false r) a =
      (r .red).length + (r .blue).length + (r .gold).length := by
  unfold flow ports
  have := port_sum (r .red) a
  have := port_sum (r .blue) a
  have := port_sum (r .gold) a
  omega

namespace Word

variable (w : Word)

def span := (layerWidth w.P w.read).toNat

def layerAt (s : Bool) (d : Nat) : Int :=
  if s then topLayer w.P w.read - d else botLayer w.P w.read + d

def strip (s : Bool) (d : Nat) := w.row s (w.layerAt s d)

def front (s : Bool) (d : Nat) := ports true (w.strip s d)

def cross (s : Bool) (d : Nat) := flow (ports false (w.strip s d)) false

theorem span_cast : (w.span : Int) = topLayer w.P w.read - botLayer w.P w.read := by
  have := botLayer_le_topLayer (w := w.read) (P := w.P) w.pos
  unfold span layerWidth
  omega

theorem span_even : w.span % 2 = 0 := by
  have := w.span_cast
  have ht := TwoCellDiagonal.topLayer_odd_of_layer_zero w.ok w.zero
  have hb := TwoCellDiagonal.botLayer_odd_of_layer_zero w.ok w.zero
  omega

theorem layerAt_parity (s : Bool) (d : Nat) : parity (w.layerAt s d) = odd d := by
  have ht := TwoCellDiagonal.topLayer_odd_of_layer_zero w.ok w.zero
  have hb := TwoCellDiagonal.botLayer_odd_of_layer_zero w.ok w.zero
  cases s <;> simp [layerAt, parity, odd] <;> omega

theorem layerAt_next (s : Bool) (d : Nat) :
    w.layerAt s (d+1) = w.layerAt s d - sign s := by
  cases s <;> simp [layerAt, sign] <;> omega

theorem strip_legal (s : Bool) (d : Nat) : Legal (odd d) (w.strip s d) := by
  rw [← w.layerAt_parity s d]
  exact w.legal s _

theorem front_zero (s : Bool) : w.front s 0 = (fun _ _ => []) := by
  let t := w.layerAt s 0 + sign s
  have he (r : Rail) : w.ids t r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hp,hl,_⟩ := w.ids_iff.mp hi
    have ha := botLayer_le_layer (w:=w.read) hp
    have hb := layer_le_topLayer (w:=w.read) hp
    cases s <;> simp [t,layerAt,sign] at hl <;> omega
  funext a r
  apply List.eq_nil_of_length_eq_zero
  have h := w.counts s t a r
  rw [show t - sign s = w.layerAt s 0 by unfold t; omega] at h
  change (w.pins s (w.layerAt s 0) a r).length = _
  rw [h]
  simp [ports, port, row, he]

theorem front_step_flow (s : Bool) (d : Nat) (a : Bool) :
    flow (w.front s (d+1)) a = flow (ports false (w.strip s d)) (!a) := by
  change flow (w.pins s (w.layerAt s (d+1))) a = _
  rw [layerAt_next, flow, w.counts, w.counts, w.counts]
  unfold flow strip
  cases a <;> cases parity (w.layerAt s d) <;> cases s <;>
    simp [previous, jump, Rail.prev, Rail.next] <;> omega

def CutAway (s : Bool) := w.cutLayer = w.layerAt (!s) 0

theorem front_step (s : Bool) (d : Nat) (hw : 14 ≤ w.span)
    (hk : w.CutAway s) (hd : d < 13) :
    w.front s (d+1) = send s (odd d) (ports false (w.strip s d)) := by
  unfold front strip
  rw [layerAt_next, ← w.layerAt_parity s d]
  apply w.step s _
  · have := w.span_cast
    rw [hk]
    cases s <;> simp [layerAt] <;> omega
  · have := w.span_cast
    rw [hk]
    cases s <;> simp [layerAt, sign] <;> omega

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

private theorem cross_lane (s : Bool) (d : Nat) (r : Rail) :
    ((ports false (w.strip s d)) false r).length =
      (List.range w.P).countP (fun i => w.isCross s d i &&
        rail w.anchor (wordPos w.read i) == r) := by
  simp only [ports, strip, port, row, List.length_map, List.filter_map,
    ← List.countP_eq_length_filter, ids]
  rw [(Delay.ranked_perm w.drift nz (cell w.anchor (w.layerAt s d) r)).countP_congr
    (p' := fun i => beta w.read i != s)
    (by intro i _; simp [event]; cases beta w.read i <;> cases s <;> rfl)]
  rw [Drift.classPhases, List.countP_filter]
  apply List.countP_congr
  intro i hi
  simp [same_cell,isCross,and_assoc]

private theorem split_three {l : List α} {p : α → Bool} {r : α → Rail} :
    l.countP p = l.countP (fun i => p i && r i == .red) +
      l.countP (fun i => p i && r i == .blue) + l.countP (fun i => p i && r i == .gold) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.countP_cons]
    cases p i <;> cases r i <;> simp <;> omega

theorem cross_count (s : Bool) (d : Nat) :
    w.cross s d = (List.range w.P).countP (w.isCross s d) := by
  rw [cross,flow,cross_lane,cross_lane,cross_lane]
  exact (split_three (r:=fun i => rail w.anchor (wordPos w.read i))).symm

def height (s : Bool) (i : Nat) : Int :=
  if s then topLayer w.P w.read - layer (wordPos w.read i)
    else layer (wordPos w.read i) - botLayer w.P w.read

theorem height_eq (s : Bool) (d i : Nat) :
    w.height s i = d ↔ layer (wordPos w.read i) = w.layerAt s d := by
  cases s <;> simp [height, layerAt] <;> omega

theorem height_bounds (s : Bool) {i : Nat} (hi : i < w.P) :
    0 ≤ w.height s i ∧ w.height s i ≤ (w.span : Int) := by
  have := w.span_cast
  have ha := botLayer_le_layer (w := w.read) hi
  have hb := layer_le_topLayer (w := w.read) hi
  cases s <;> simp [height] <;> omega

theorem height_step (s : Bool) (i : Nat) :
    w.height s (i+1) = w.height s i + (if beta w.read i != s then 1 else -1) := by
  cases s <;> cases hd : outDir w.read i <;>
    simp [height, beta, layer_wordPos_succ, hd, layerDelta] <;> omega

theorem height_last (s : Bool) : w.height s w.P = w.height s 0 := by
  have hd : wordPos w.read w.P = vector := w.drift
  have hz : wordPos w.read 0 = (0,0) := rfl
  rw [height, height, hd, hz]
  rfl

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
    · have ha := mono j w.P (by omega) (Nat.le_refl _) (by simp [height, htj])
      have hb := mono 0 i (by omega) (by omega) (by omega)
      simp [height, hti] at hb
      omega
    · have ha := mono i w.P (by omega) (Nat.le_refl _) (by simp [height, hti])
      have hb := mono 0 j (by omega) (by omega) (by omega)
      simp [height, htj] at hb
      omega
  · omega

theorem strip_small (s : Bool) (d : Nat) :
    ∀ b, ∀ e ∈ w.strip s d b, Small e.time := by
  intro b e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  exact w.clock_small (w.ids_iff.mp hi).1

theorem far_flow (s : Bool) (d : Nat) (a : Bool) :
    flow (ports false (w.strip s d)) a = w.cross s d := by
  have h := w.front_flow s d (!a)
  rw [w.front_step_flow, Bool.not_not] at h
  exact h

end Word
end LangtonsAnt.RankPorts.Triad

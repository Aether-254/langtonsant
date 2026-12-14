import VaultPorts

/-!
# Every cut has exact port counts

The final projected signature is proved from count transport alone.
Exact lag transport is requested only strictly inside the selected prefix.
-/
namespace LangtonsAnt.RankPorts.Vault.Word
open Triad (Rail vector nz rail same_cell jump)
variable (w : Word)

def strip (s : Bool) (d : Nat) := w.row s (w.layerAt s d)

def front (s : Bool) (d : Nat) := Triad.ports true (w.strip s d)

def cross (s : Bool) (d : Nat) := Triad.flow (Triad.ports false (w.strip s d)) false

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

theorem active_layer {s : Bool} (hs : s = w.side) {d : Nat} (hd : d < w.depth) :
    w.active (w.layerAt s d) := by
  unfold active delta layerAt
  subst s
  cases w.side <;> simp <;> omega

theorem strip_legal (ht : w.Trimmed) {s : Bool} (hs : s = w.side)
    {d : Nat} (hd : d < w.depth) : Triad.Legal (odd d) (w.strip s d) := by
  rw [← w.layerAt_parity s d]
  exact w.legal ht s _ (w.active_layer hs hd)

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
  simp [Triad.ports, port, row, he]

theorem front_step_flow (s : Bool) (d : Nat) (a : Bool) :
    Triad.flow (w.front s (d+1)) a = Triad.flow (Triad.ports false (w.strip s d)) (!a) := by
  change Triad.flow (w.pins s (w.layerAt s (d+1))) a = _
  rw [layerAt_next, Triad.flow, w.counts, w.counts, w.counts]
  unfold Triad.flow strip
  cases a <;> cases parity (w.layerAt s d) <;> cases s <;>
    simp [Triad.previous, jump, Rail.prev, Rail.next] <;> omega

theorem front_step {s : Bool} (hs : s = w.side) {d : Nat} (hd : d+1 < w.depth) :
    w.front s (d+1) = Triad.send s (odd d) (Triad.ports false (w.strip s d)) := by
  unfold front strip
  rw [layerAt_next, ← w.layerAt_parity s d]
  apply w.step s _ (w.active_layer hs (by omega))
  rw [← layerAt_next]
  exact w.active_layer hs hd

theorem front_shape (s : Bool) (d : Nat) :
    Triad.shape (w.front s (d+1)) = Triad.shape (Triad.send s (odd d) (Triad.ports false (w.strip s d))) := by
  have he (a : Bool) (r : Rail) :
      (w.front s (d+1) a r).length = (Triad.send s (odd d) (Triad.ports false (w.strip s d)) a r).length := by
    change (w.pins s (w.layerAt s (d+1)) a r).length = _
    rw [layerAt_next,w.counts,w.layerAt_parity]
    simp [Triad.send,strip]
  simp only [Triad.shape,he]

theorem front_equal (s : Bool) (d : Nat) :
    Triad.flow (w.front s d) true = Triad.flow (w.front s d) false := by
  induction d with
  | zero => rw [front_zero]; rfl
  | succ d ih =>
    rw [front_step_flow, front_step_flow]
    have ha := Triad.flow_sum (w.strip s d) false
    have hb := Triad.flow_sum (w.strip s d) true
    unfold front at ih
    simp only [Bool.not_true, Bool.not_false]
    omega

theorem front_flow (s : Bool) (d : Nat) (a : Bool) :
    Triad.flow (w.front s (d+1)) a = w.cross s d := by
  cases a
  · rw [← front_equal, front_step_flow]; rfl
  · rw [front_step_flow]; rfl

theorem opposite_front (s : Bool) {d n : Nat} (h : d + n = w.span) :
    Triad.ports false (w.strip s d) = w.front (!s) n := by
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
    ((Triad.ports false (w.strip s d)) false r).length =
      (List.range w.P).countP (fun i => w.isCross s d i &&
        rail w.anchor (wordPos w.read i) == r) := by
  simp only [Triad.ports, strip, port, row, List.length_map, List.filter_map,
    ← List.countP_eq_length_filter, ids]
  rw [(Delay.ranked_perm w.drift nz (Triad.cell w.anchor (w.layerAt s d) r)).countP_congr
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
  rw [cross,Triad.flow,cross_lane,cross_lane,cross_lane]
  exact (split_three (r:=fun i => rail w.anchor (wordPos w.read i))).symm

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

theorem strip_small (ht : w.Trimmed) {s : Bool} (hs : s = w.side) {d : Nat} (hd : d < w.depth) :
    ∀ b, ∀ e ∈ w.strip s d b, Small e.time := by
  intro b e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  obtain ⟨hp,hx,_⟩ := w.ids_iff.mp hi
  exact w.clock_small ht (w.live_iff.mpr ⟨hp,hx.symm ▸ w.active_layer hs hd⟩)

theorem far_flow (s : Bool) (d : Nat) (a : Bool) :
    Triad.flow (Triad.ports false (w.strip s d)) a = w.cross s d := by
  have h := w.front_flow s d (!a)
  rw [w.front_step_flow, Bool.not_not] at h
  exact h

end LangtonsAnt.RankPorts.Vault.Word

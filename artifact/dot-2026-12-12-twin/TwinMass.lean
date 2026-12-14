import TwinStrip
import OddTransit

/-! # Paired charges for the two-lane window -/

namespace LangtonsAnt.RankPorts.TwinWall.Word
open Word104

variable (w : Word)

def money (P : Nat) (s p : Bool) := if s == p then P/4 - 1 else P/4 + 1

def heads (dir : Direction) (i : Nat) := decide (outDir w.read i = dir)

private def tally (n : Nat) (dir : Direction) := (List.range n).countP (w.heads dir)

private theorem tally_succ (n : Nat) (d : Direction) :
    w.tally (n+1) d = w.tally n d + (if outDir w.read n = d then 1 else 0) := by
  simp [tally, List.range_succ, List.countP_append, heads]

private theorem tallies (n : Nat) :
    w.tally n .north + w.tally n .south + w.tally n .east + w.tally n .west = n ∧
    w.tally n .east + w.tally n .west =
      w.tally n .north + w.tally n .south + (if (inDir w.read n).horizontal then 1 else 0) ∧
    (w.tally n .east : Int) - w.tally n .west = (wordPos w.read n).1 ∧
    (w.tally n .north : Int) - w.tally n .south = (wordPos w.read n).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have ha : inDir w.read (n+1) = outDir w.read n := rfl
    have hp : wordPos w.read (n+1) = move (wordPos w.read n) (outDir w.read n) := rfl
    have hd : (inDir w.read n).horizontal = !(outDir w.read n).horizontal := by
      unfold outDir
      cases inDir w.read n <;> cases w.read n <;> rfl
    rw [hd] at ih
    simp only [ha, hp, tally_succ]
    cases h : outDir w.read n <;>
      simp [h, move, Direction.horizontal] at ih ⊢ <;> omega

theorem tally_eq (s p : Bool) :
    (List.range w.P).countP (w.heads (towards s p)) = money w.P s p := by
  have hp := w.period
  have h := w.tallies w.P
  have h₁ : wordPos w.read w.P = (2,-2) := w.drift
  have h₂ : inDir w.read w.P = .north := w.ok.1
  simp only [h₁, h₂, Direction.horizontal, Bool.false_eq_true, ↓reduceIte, tally] at h
  cases s <;> cases p <;> simp only [towards, money, Bool.false_eq_true, ↓reduceIte,
    Bool.true_beq, Bool.false_beq, Bool.not_false, Bool.not_true] <;> omega

def cost (s : Bool) (n : Nat) (p : Bool) :=
  (List.range w.P).countP fun i => decide (w.height s i < n) && w.heads (towards s p) i

theorem cost_zero (s p : Bool) : w.cost s 0 p = 0 := by
  apply List.countP_eq_zero.mpr
  intro i hi
  have := (w.height_bounds s (List.mem_range.mp hi)).1
  simp [show ¬w.height s i < (0 : Int) by omega]

theorem heads_iff (s p : Bool) (i : Nat) :
    w.heads (towards s p) i = true ↔
      (beta w.read i != s) = true ∧ parity (layer (wordPos w.read i)) = p := by
  have hp : parity (layer (wordPos w.read i)) = (outDir w.read i).horizontal := by
    have hh : (outDir w.read i).horizontal = !(inDir w.read i).horizontal := by
      unfold outDir
      cases inDir w.read i <;> cases w.read i <;> rfl
    rw [hh, inDir_horizontal_eq]
    by_cases he : layer (wordPos w.read i) % 2 = 0
    · simp [he, parity]
    · simp [show layer (wordPos w.read i) % 2 = 1 by omega, parity]
  rw [hp]
  cases h : outDir w.read i <;> cases s <;> cases p <;>
    simp [heads, h, beta, Direction.horizontal, towards]

theorem cost_total (s p : Bool) : w.cost s w.span p = money w.P s p := by
  rw [← tally_eq, cost]
  apply List.countP_congr
  intro i hi
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
  have hb := ((w.heads_iff s p i).mp ha).1
  have hh := w.height_step s i
  rw [ite_eq_left hb] at hh
  have hx : w.height s (i+1) ≤ w.span := by
    by_cases hj : i + 1 = w.P
    · rw [hj, height_last]
      exact (w.height_bounds s w.pos).2
    · have := List.mem_range.mp hi
      exact (w.height_bounds s (by omega : i+1 < w.P)).2
  omega

theorem cost_step (s : Bool) (d : Nat) (p : Bool) :
    w.cost s (d+1) p = w.cost s d p + if odd d = p then w.cross s d else 0 := by
  rw [cost, cost, cross_count]
  have he (i : Nat) (hi : w.height s i = d) :
      w.heads (towards s p) i = true ↔ (beta w.read i != s) = true ∧ odd d = p := by
    rw [heads_iff, (w.height_eq s d i).mp hi, layerAt_parity]
  by_cases hp : odd d = p
  · rw [ite_eq_left hp]
    apply split_count
    intro i _
    by_cases hi : w.height s i = d
    · have hl := (w.height_eq s d i).mp hi
      by_cases hb : beta w.read i = s <;>
        simp [hi, isCross, hl, he i hi, hp, hb, show (d : Int) < d + 1 by omega]
    · have hl := mt (w.height_eq s d i).mpr hi
      have he' : w.height s i < ↑(d+1 : Nat) ↔ w.height s i < d := by omega
      simp only [isCross, hl, he', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
  · simp only [ite_eq_right hp, Nat.add_zero]
    apply List.countP_congr
    intro i _
    by_cases hi : w.height s i = d
    · simp [he i hi, hp]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by omega, hb⟩

theorem cost_split (s : Bool) {d n : Nat} (h : d + n = w.span) (p : Bool) :
    w.cost s d p + w.cost (!s) n (!p) = money w.P s p := by
  induction d generalizing n with
  | zero =>
    rw [cost_zero, show n = w.span by omega, cost_total]
    cases s <;> cases p <;> simp [money]
  | succ d ih =>
    have he := ih (n := n+1) (by omega)
    rw [cost_step] at he
    rw [cost_step, w.cross_opposite s (show d+n+1 = w.span by omega)]
    have hi : odd n = !(odd d) := by
      have := w.span_even
      by_cases ho : n % 2 = 1
      · simp [odd, ho, show d % 2 ≠ 1 by omega]
      · simp [odd, ho, show d % 2 = 1 by omega]
    have hn : odd n = !p ↔ odd d = p := by rw [hi]; cases p <;> cases odd d <;> decide
    simp only [hn] at he
    omega

def mass (s : Bool) (d : Nat) := w.cost s d false + w.cost s d true

theorem mass_step (s : Bool) (d : Nat) :
    w.mass s (d+1) = w.mass s d + w.cross s d := by
  unfold mass
  rw [cost_step, cost_step]
  cases odd d <;> simp <;> omega

theorem mass_gap (s : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span) :
    w.mass s d + (n-d) ≤ w.mass s n := by
  induction n with
  | zero => rw [show d = 0 by omega]; omega
  | succ n ih =>
    by_cases h : d = n+1
    · rw [h]; omega
    have hx := ih (by omega) (by omega)
    have hp := w.cross_pos s (d := n) (by omega)
    rw [mass_step]
    omega

theorem local_charge (d : Nat) : w.wall.charge d = w.mass w.side d := by
  unfold Vault.Wall.charge mass cost
  apply split_count
  intro i _
  change (if decide (w.height w.side i < d ∧ w.height w.side i < w.height w.side (i+1))
          then 1 else 0) = _
  rw [height_step]
  simp only [Bool.and_eq_true,decide_eq_true_eq,heads_iff]
  cases parity (layer (wordPos w.read i)) <;>
    by_cases ht : w.height w.side i < d <;> by_cases hx : beta w.read i = w.side <;>
    simp [ht,hx] <;> omega

theorem last_cross (hd : 0 < w.depth) :
    w.window.exits = w.cross w.side (w.depth-1) := by
  have hr : w.wall.charge (w.depth-1) + w.window.exits = w.wall.charge w.depth := w.wall.last hd
  rw [local_charge,local_charge] at hr
  have hh := w.mass_step w.side (w.depth-1)
  rw [show w.depth-1+1=w.depth by omega] at hh
  omega

theorem trimmed_of_budget (hd : 0 < w.depth) (hc : w.mass w.side w.depth ≤ 38)
    (hb : 2*(w.mass w.side w.depth + w.cross w.side (w.depth-1))+4 ≤ w.horizon.ticks) :
    w.Trimmed := by
  refine ⟨?_,w.wall.small_of_charge hd ?_⟩
  · rw [window,w.wall.fits_iff hd]
    change 2*(w.wall.charge w.depth + w.window.exits) + 4 ≤ w.horizon.ticks
    rw [local_charge,last_cross _ hd];exact hb
  · change w.wall.charge w.depth ≤ 38
    rw [local_charge];exact hc

theorem trimmed_of_mass (hd : 0 < w.depth) (hc : w.mass w.side w.depth ≤ 38)
    (hb : 4*w.mass w.side w.depth + 6 ≤ w.horizon.ticks + 2*w.depth) : w.Trimmed := by
  have he := w.wall.charge_floor (w.zero_height w.side)
    (show w.depth-1 ≤ w.wall.depth by change _ ≤ w.depth;omega)
  rw [local_charge] at he
  have hh := w.mass_step w.side (w.depth-1)
  rw [show w.depth-1+1=w.depth by omega] at hh
  exact w.trimmed_of_budget hd hc (by omega)

/-- Both adjacent cuts counted away from the same wall give the entire
    occupancy of this row, since the previous cut can be turned around. -/
theorem cross_pair (s : Bool) {k : Nat} (hk : 0 < k) (hw : k ≤ w.span) :
    w.cross s (k-1) + w.cross s k =
      (layerPhases w.P w.read (w.layerAt s k)).length := by
  have he : w.layerAt (!s) (w.span-k) = w.layerAt s k := by
    have := w.span_cast
    cases s <;> simp [layerAt] <;> omega
  rw [w.cross_opposite s (n:=w.span-k) (by omega),w.cross_count,w.cross_count,
    layerPhases,← List.countP_eq_length_filter]
  symm
  apply split_count
  intro i _
  simp only [isCross,he]
  by_cases a : beta w.read i = true <;> by_cases b : layer (wordPos w.read i) = w.layerAt s k <;>
    cases s <;> simp_all

/-- Even depth means odd absolute layer, measured from either wall. -/
theorem cross_four (s : Bool) {k : Nat} (hk : 0 < k) (hw : k < w.span)
    (ho : k % 2 = 0) : 4 ≤ w.cross s (k-1) + w.cross s k := by
  rw [w.cross_pair s hk (by omega)]
  have := w.span_cast
  have ht := TwoCellDiagonal.topLayer_odd w.ok w.drift
  have hb := TwoCellDiagonal.botLayer_odd w.ok w.drift
  apply OddTransit.four w.ok (by rw [w.drift];rfl) <;>
    cases s <;> simp [layerAt] <;> omega

/-- Odd prefix endpoints leave an integral number of disjoint pairs,
    each centred at an even positive interior depth. -/
theorem mass_pair_gap (s : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span)
    (ho : d % 2 = 1) (hp : n % 2 = 1) :
    w.mass s d + 2*(n-d) ≤ w.mass s n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : d = n
    · rw [he];omega
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1+1 := ⟨n-2, by omega⟩
    have := ih j (by omega) (by omega) (by omega) (by omega)
    have hh := w.cross_four s (k:=j+1) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hh
    rw [w.mass_step, w.mass_step]
    omega

/-- General endpoints can each lose at most one tick of the pair gain.
    This is convenient for arbitrary remaining seam widths. -/
theorem mass_gap_sharp (s : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span) :
    w.mass s d + 2*(n-d) + d%2 + n%2 ≤ w.mass s n + 2 := by
  let a := d + (1 - d%2)
  let b := n - (1 - n%2)
  by_cases h : a ≤ b ∧ b%2 = 1
  · have ha := w.mass_gap s (d:=d) (n:=a) (by unfold a;omega)
      (by unfold a b at *;omega)
    have hp := w.mass_pair_gap s h.1 (by unfold b;omega) (by unfold a;omega) h.2
    have hb := w.mass_gap s (d:=b) (n:=n) (by unfold b;omega) hn
    unfold a b at *
    omega
  · have := w.mass_gap s hd hn
    unfold a b at *
    omega

theorem mass_full (s : Bool) : 2*w.mass s w.span = w.P := by
  have hp := w.period
  have hz := w.pos
  rw [mass,w.cost_total,w.cost_total]
  cases s <;> simp [money] <;> omega

theorem split_mass (s : Bool) {d n : Nat} (h : d+n=w.span) :
    2*(w.mass s d + w.mass (!s) n) = w.P := by
  have he := w.cost_split s h false
  have ho := w.cost_split s h true
  have ht := w.mass_full s
  unfold mass at ht ⊢
  rw [w.cost_total,w.cost_total] at ht
  simp only [Bool.not_false,Bool.not_true] at he ho
  omega

end LangtonsAnt.RankPorts.TwinWall.Word

import PaddedStrip

/-! # Paired charges before the seventh interface -/

namespace LangtonsAnt.RankPorts.ShortWord
open Word104

variable (w : ShortWord)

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

theorem account_gap (s p : Bool) {d n : Nat} (hd : d ≤ n) (hn : n ≤ w.span) :
    w.cost s d p + (n-d)/2 ≤ w.cost s n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = d
    · rw [he]; omega
    by_cases hf : n = d+1
    · rw [hf, cost_step]; omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2, by omega⟩
    have hx := ih k (by omega) (by omega) (by omega)
    have h₁ := w.cross_pos s (d := k) (by omega)
    have h₂ := w.cross_pos s (d := k+1) (by omega)
    have ho : odd (k+1) = !(odd k) := by
      by_cases h : k%2 = 1
      · simp [odd, h, show (k+1)%2 ≠ 1 by omega]
      · simp [odd, h, show (k+1)%2 = 1 by omega]
    rw [cost_step, cost_step, ho]
    cases odd k <;> cases p <;> simp <;> omega


theorem gap_pair (s : Bool) {d : Nat} (hd : d ≤ 7) (hw : 14 ≤ w.span) :
    w.cost s d s + (if odd d = s then (7-d+1)/2 else (7-d)/2) ≤ w.cost s 7 s := by
  have he := w.account_gap s s (d := d) (n := 7) hd (by omega)
  split
  next hp =>
    by_cases h : d=7
    · rw [h]; omega
    have ha := w.account_gap s s (d := d+1) (n := 7) (by omega) (by omega)
    have hb := w.cross_pos s (d := d) (by omega)
    rw [cost_step, ite_eq_left hp] at ha
    omega
  next => exact he

theorem joint (hw : 14 ≤ w.span) :
    w.mass true 7 + w.mass false 7 ≤ 50 ∧
    w.cost true 7 true + w.cost false 7 false ≤ 24 := by
  have he := w.cost_split true (d := 7) (n := w.span-7) (by omega) true
  have ho := w.cost_split true (d := 7) (n := w.span-7) (by omega) false
  have hh := w.account_gap false false (d := 7) (n := w.span-7) (by omega) (by omega)
  have hx := w.mass_gap false (d := 7) (n := w.span-7) (by omega) (by omega)
  have hp := w.limit
  simp [money, mass] at he ho hx ⊢
  omega

end LangtonsAnt.RankPorts.ShortWord

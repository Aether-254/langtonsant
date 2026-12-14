import WidePairGap
import WideOddTransit

namespace LangtonsAnt.RankPorts.WideWord

/-- Two equal odd-cut windows leave an even middle of paired cuts.
Each pair pays four crossings, in either orientation. -/
theorem odd_window_reserve (w : WideWord) (s : Bool) {q : Nat}
    (hq : q % 2 = 1) (hw : 2 * q ≤ w.span) :
    w.mass s q + w.mass (!s) q + 2 * (w.span - 2 * q) ≤ w.P / 2 := by
  have ht := w.cost_split s (d := q) (n := w.span - q) (by omega) true
  have hf := w.cost_split s (d := q) (n := w.span - q) (by omega) false
  have hg := w.mass_gap_of_pairs (!s)
    (fun _ h₀ h₁ h₂ => w.cross_four (!s) h₀ h₁ h₂)
    (d := q) (n := w.span - q) (by omega) (by omega)
  have he := w.span_even
  have hp := w.period
  have hz := w.pos
  cases s <;> simp [mass, money] at ht hf hg ⊢ <;> omega

/-- If the certified upper threshold fails, the deeper lower window
has a strictly smaller admissible crossing budget. -/
theorem seven_below_top (w : WideWord) (hw : 14 ≤ w.span)
    (h : 34 < w.mass true 7) :
    w.mass false 7 + 2 * (w.span - 14) ≤ w.P / 2 - 35 := by
  have hh := w.odd_window_reserve true (q := 7) (by decide) (by omega)
  simp only [Bool.not_true] at hh
  omega

theorem seven132 (w : WideWord) (hP : w.P = 132)
    (hw : 16 ≤ w.span) :
    w.mass true 7 ≤ 34 ∨ w.mass false 7 ≤ 27 := by
  by_cases ht : w.mass true 7 ≤ 34
  · exact Or.inl ht
  · right
    have h := w.seven_below_top (by omega) (by omega)
    omega

#print axioms odd_window_reserve
#print axioms seven_below_top
#print axioms seven132
end LangtonsAnt.RankPorts.WideWord

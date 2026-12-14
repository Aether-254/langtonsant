import WideMass
import OddTransit

/-! # The exact incidence formula and paired cut gaps in the two-lane clock -/
namespace LangtonsAnt.RankPorts.WideWord
variable (w : WideWord)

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

end LangtonsAnt.RankPorts.WideWord

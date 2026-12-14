import WindowBound
import LowEighteen

/-! ## Local sparse obstructions to standard reversed motion -/
namespace LangtonsAnt.LowBlack.AtWindow

theorem reverse_obstruction (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys, Covers xs (run s n) ys → ys.length < 18 →
      Exposed (fun v => EventuallyStandard (back v)) xs (run s n) ys :=
  expose s xs (fun v => EventuallyStandard (back v)) fun c hf he => c.standard_eighteen hf he

theorem reverse_window (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys, Covers xs (run s n) ys →
      EventuallyStandard (back (crop xs (run s n))) →
      17 ≤ ys.length ∧
      (ys.length = 17 → ∃ q ∈ ys, q ∉ xs ∧ (run s n).board q = true ∧
        ¬ EventuallyStandard (back (crop (q::xs) (run s n)))) :=
  uniform s xs (fun v => EventuallyStandard (back v)) fun c hf he => c.standard_eighteen hf he

theorem reverse_plus_one (s : State) (xs : List Point) :
    ∃ T, ∀ n ≥ T, ∀ ys, Covers xs (run s n) ys →
      EventuallyStandard (back (crop xs (run s n))) →
      (∀ q ∈ ys, q ∉ xs → (run s n).board q = true →
        EventuallyStandard (back (crop (q::xs) (run s n)))) → 18 ≤ ys.length := by
  obtain ⟨T,hT⟩ := reverse_window s xs
  refine ⟨T,fun n hn ys hy hp hq => ?_⟩
  obtain ⟨hl,he⟩ := hT n hn ys hy hp
  apply Nat.le_of_not_gt
  intro hh
  obtain ⟨q,ha,hb,hc,hd⟩ := he (by omega)
  exact hd (hq q ha hb hc)

end LangtonsAnt.LowBlack.AtWindow

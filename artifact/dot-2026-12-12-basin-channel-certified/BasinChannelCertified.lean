import BasinChannelLower
import BasinChannelUpper

/-!
# Ten is the exact universal exterior axial separation

The two signs give the lower bound through the symbolic
rebound theorem. The sharp upper bound comes from an actual
standard track, not from failure of a larger search.
-/
namespace LangtonsAnt.Basin.Cape.Channel

theorem sharp (k : Nat) : Universal k ↔ k≤10 :=
  threshold lower_checked upper_checked k

theorem ten : Universal 10 :=
  (sharp 10).mpr (Nat.le_refl 10)

theorem outside {s : State} (hf : FiniteSupport s.board) (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Apart 10 (run s i).pos (run s j).pos :=
  ten s hf F T

end LangtonsAnt.Basin.Cape.Channel

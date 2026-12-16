import BasinConeGap
import BasinConeOrigin

/-!
# Both signed gates imply a nine-unit axial separation

The two finite `Closed` statements remain explicit. No aggregate
launch table, crossing lower bound or periodicity is assumed here.
-/
namespace LangtonsAnt.Basin.Cone

variable {s : State}

theorem signed (low : Closed 8 false) (high : Closed 8 true) : Law := by
  intro s hf he ht q
  cases q
  · exact low.reach hf he ht
  · exact high.reach hf he ht

theorem Checked.law (h : Checked) : Law := signed (h false) (h true)

theorem Checked.after (h : Checked) (hf : FiniteSupport s.board) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ Pair (run s i).pos (run s j).pos :=
  Law.after h.law hf T

theorem Checked.outside (h : Checked) (hf : FiniteSupport s.board)
    (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Pair (run s i).pos (run s j).pos :=
  Law.outside h.law hf F T

end LangtonsAnt.Basin.Cone

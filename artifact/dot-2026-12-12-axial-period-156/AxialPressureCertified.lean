import AxialPeriod156
import AxialPressureShape
import AxialBudget156

namespace LangtonsAnt
open AxialRails.Search

/-- Saturation of the two-wall lower bound fixes the transverse height
in an axial period-156 candidate; both extrema occur in the first cycle. -/
theorem HighwayFrom.horizontal_height_at_156 {s : State} {T : Nat} {a : Int}
    (h : HighwayFrom s T 156 (a,0)) (hf : FiniteSupport s.board) :
    ∃ B : Int, (∀ n≥T, B ≤ (run s n).pos.2 ∧ (run s n).pos.2 ≤ B+9) ∧
      ∃ i j, i<156 ∧ j<156 ∧ (run s (T+i)).pos.2=B ∧ (run s (T+j)).pos.2=B+9 :=
  HighwayFrom.horizontal_height_at_156_of_caps Stream.bottomFourteen Stream.topTwentyOne h hf

theorem HighwayFrom.vertical_width_at_156 {s : State} {T : Nat} {a : Int}
    (h : HighwayFrom s T 156 (0,a)) (hf : FiniteSupport s.board) :
    ∃ B : Int, (∀ n≥T, B ≤ (run s n).pos.1 ∧ (run s n).pos.1 ≤ B+9) ∧
      ∃ i j, i<156 ∧ j<156 ∧ (run s (T+i)).pos.1=B ∧ (run s (T+j)).pos.1=B+9 :=
  HighwayFrom.vertical_width_at_156_of_caps Stream.bottomFourteen Stream.topTwentyOne h hf

theorem canonical_east_budget_at_156 {w : Nat → Bool}
    (h : ConsistentWord 156 w) (hd : wordDrift 156 w=(2,0)) :
    ∃ l : Int, TwoCellAxial.nCnt 156 w (l-1)=0 ∧ TwoCellAxial.nCnt 156 w (l+9)=0 ∧
      (∀ z : Int, l≤z → z<l+9 → 0<TwoCellAxial.nCnt 156 w z) ∧
      (AxialRails.traffic 156 w l true 5, TwoCellAxial.nCnt 156 w (l+5),
        AxialRails.traffic 156 w (l+9) false 3) ∈ [(15,2,22),(15,1,23),(16,1,22)] :=
  AxialRails.wall_saturation_156_of_caps Stream.bottomFourteen Stream.topTwentyOne h hd

#print axioms canonical_east_budget_at_156
#print axioms HighwayFrom.horizontal_height_at_156
#print axioms HighwayFrom.vertical_width_at_156
end LangtonsAnt

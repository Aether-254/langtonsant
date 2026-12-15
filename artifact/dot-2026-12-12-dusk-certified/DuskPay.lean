import DuskImpact
import LagoonCertified
import Exact132Verified

/-!
# Consequences of the lower nine-cut certificate

The standalone cap on wide words and the six-per-layer estimate do
not use the period-132 classification. The latter result is used only
for the narrow branch in `split_of_check`.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Dusk
open DiagonalFrame
variable {P : Nat} {r : Nat → Bool}

theorem edge_of_check (hv : deeper.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) (hp : P ≤ 144) :
    P=144 ∧ layerWidth P r=18 ∧ charge P r true 9=32 ∧ charge P r false 9=40 := by
  have := paired_budget h hd (d:=9) (n:=9) (by omega)
  have := forty_of_check hv h hd (by omega)
  have := upper_nine h hd (by omega)
  have := wide_of_deeper hv h hd hw
  omega

theorem six_of_check (hv : deeper.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    6*layerWidth P r+28 ≤ (P:Int) := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw : 18 ≤ layerWidth P r
  · have := lagoon_charge h hd hw
    have := forty_of_check hv h hd (by omega)
    have := upper_nine h hd (by omega)
    omega
  · have := period_width h hd
    omega

theorem split_of_check (hv : deeper.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    (P=104 ∧ layerWidth P r=10) ∨ 4*layerWidth P r+72 ≤ (P:Int) := by
  by_cases hp : P<136
  · have := MidPeriod.consistent_period_below_136 h hp
    have := (equality h hd).mpr this
    omega
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw : 18 ≤ layerWidth P r
  · exact .inr (wide_of_deeper hv h hd hw).1
  · omega

theorem physical_of_check (hv : deeper.work.good)
    {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 6*W+28 ≤ (P:Int) ∧
      ((P=104 ∧ W=10 ∧ EventuallyStandard s) ∨ 4*W+72 ≤ (P:Int)) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  refine ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    six_of_check hv hc hd,?_⟩
  rcases split_of_check hv hc hd with ⟨hp,hw⟩|hw
  · exact .inl ⟨hp,hw,(MidPeriod.physical_period_below_136 hf (by omega) (by omega) h).2⟩
  · exact .inr hw

end LangtonsAnt.RankPorts.TwinWall.Dusk

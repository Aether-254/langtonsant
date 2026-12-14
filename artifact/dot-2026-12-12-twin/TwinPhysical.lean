import TwinSharp
import DiagonalFrame

/-!
# Exact physical interpretation of the sharp two-cell overhead

All phases from the stated tail start are controlled. Optimality is
also stated using pairs of phases, requiring no strip-width object.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open DiagonalFrame
variable {s : State} {T P : Nat} {v : Point}

theorem physical_attained :
    Exact highwaySeed.toState 0 (-2,-2) 10 := by
  obtain ⟨r,hc,hd,he⟩ := aligned highwaySeed_finite highwaySeed_highway (by decide)
    (k:=2) (by decide) (by decide) (by decide)
  rw [aligned_width hc hd] at he
  exact he

namespace Checked

theorem exact (tab : Checked) (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 2) (hy : v.2.natAbs = 2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 4*W+64 ≤ (P:Int) ∧
      ((P=104 ∧ W=10 ∧ EventuallyStandard s) ∨
       (P=128 ∧ W=16) ∨ 4*W+68 ≤ (P:Int)) := by
  obtain ⟨r,hc,hd,he⟩ := aligned hf h (positive h (by omega)) (by decide : 0<2) hx hy
  refine ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    tab.sharp hc hd,?_⟩
  rcases tab.split hc hd with ⟨hp,hw⟩|hrest
  · subst P
    exact .inl ⟨rfl,hw,Period104Certified.standard_of_translation hf h⟩
  · exact .inr hrest

theorem difference (tab : Checked) (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 2) (hy : v.2.natAbs = 2) {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    4*(transverse v (run s i).pos - transverse v (run s j).pos)+64 ≤ (P:Int) := by
  obtain ⟨_,he,_,hc,_⟩ := tab.exact hf h hx hy
  have := he.diff hi hj
  omega

theorem physical_optimal (tab : Checked) (C : Int) :
    (∀ {s : State} {T P : Nat} {v : Point},
      FiniteSupport s.board → HighwayFrom s T P v → v.1.natAbs=2 → v.2.natAbs=2 →
      ∀ {i j : Nat}, T ≤ i → T ≤ j →
        4*(transverse v (run s i).pos - transverse v (run s j).pos)+C ≤ (P:Int)) ↔ C ≤ 64 := by
  constructor
  · intro hu
    obtain ⟨i,_,j,_,he⟩ := physical_attained.first highwaySeed_highway (by decide) (by decide)
    have := hu highwaySeed_finite highwaySeed_highway (by decide) (by decide)
      (Nat.zero_le (0+i)) (Nat.zero_le (0+j))
    omega
  · intro hc s T P v hf h hx hy i j hi hj
    have := tab.difference hf h hx hy hi hj
    omega

end Checked

end LangtonsAnt.RankPorts.TwinWall

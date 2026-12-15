import LagoonEnds
import CoralCertified

/-!
# One sixfold bound for every nonzero diagonal winding

The argument here uses the local oriented prices and the exposed
wall parity. No numerical wall-clock search is required.
-/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool}

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    6*layerWidth P r + 2*((wordDrift P r).1%2) ≤ (P:Int)+8 := by
  have := lanes h hz
  by_cases hk : 3 ≤ (wordDrift P r).1.natAbs
  · exact Coral.period_width h hz hk
  obtain ⟨w,hw,hd,he⟩ := DiagonalFrame.normalize h hz
  rw [show (wordDrift P r).1.natAbs=2 by omega] at hd
  have hp := two hw hd
  omega

theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧
      6*W + 2*(v.1%2) ≤ (P:Int)+8 := by
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  have hp := period_width hw hz
  rw [hd] at hp
  refine ⟨_,hwW,layerWidth_even_of_layer_zero hw hz,?_⟩
  simp only at hp
  omega

theorem difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    6*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      +2*(v.1%2) ≤ (P:Int)+8 := by
  obtain ⟨_,hw,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

end LangtonsAnt.OddTransit.Lagoon

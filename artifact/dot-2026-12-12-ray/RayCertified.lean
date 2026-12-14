import RayWidth
import CometSeal

/-!
# A 26/5 transverse coefficient for diagonal tails
-/

namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool}

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) ∧
      26*layerWidth P r ≤ 5*(P:Int)+36 := by
  have hp := word_price Comet.checked h hz
  exact ⟨hp,linear_of_price hp⟩

theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      26*W ≤ 5*(P:Int)+36 :=
  physical_price Comet.checked hf h hx he

theorem difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    26*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      ≤ 5*(P:Int)+36 := by
  obtain ⟨_,hw,_,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

end LangtonsAnt.OddTransit.Ray

import SparkWidth
import SparkChecked

/-!
# Five visits per odd row, up to a bounded end correction, for diagonal tails
-/

namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool}

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) ∧
      5*layerWidth P r ≤ (P:Int)+6 := by
  have hp := word_price checked h hz
  exact ⟨hp,linear_of_price (layerWidth_even_of_layer_zero h hz) hp⟩

theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      5*W ≤ (P:Int)+6 :=
  physical_price checked hf h hx he

theorem difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    5*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      ≤ (P:Int)+6 := by
  obtain ⟨_,hw,_,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

theorem protected_flank {t : Int} (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (hu : t+4 < topLayer P r)
    (ho : t%2=1) (ha : Wall.visits P r t ≤ 5) (hc : Wall.visits P r (t+4) ≤ 5) :
    5 ≤ Wall.visits P r (t+2) :=
  no_flanked checked h hz hk hl hu ho ha hc

theorem protected_pair {t : Int} (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t) (hu : t+4 < topLayer P r)
    (ho : t%2=1) (ha : Wall.visits P r t ≤ 4) (hc : Wall.visits P r (t+4) ≤ 4) :
    6 ≤ Wall.visits P r (t+2) :=
  no_alternate checked h hz hk hl hu ho ha hc

end LangtonsAnt.OddTransit.Spark

import PelagicWall
import SignedFrame

/-!
# The 11/2 diagonal span estimate

The pressure calculation uses only named lanes. Consequently neither
the winding nor the number of occupied lanes is bounded here. The
integer price rounds the lower bound for P/2 to the correct parity.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool}

theorem positive_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) :
    11*layerWidth P r ≤ 2*(P:Int)+14 := by
  by_cases hw : 6 ≤ layerWidth P r
  · have := (ledger h hz hk).half h hz hw (B:=15) (ends h hz hk (by omega))
    have := layerWidth_even_of_layer_zero h hz
    omega
  · have := Wall.half_price h hz
    have := layerWidth_even_of_layer_zero h hz
    omega

def halfPrice (W : Int) : Nat := (11*W-11).toNat / 4

def price (k W : Int) : Int :=
  2*(halfPrice W : Int) + 2*((k - halfPrice W)%2)

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) ∧
      11*layerWidth P r ≤ 2*(P:Int)+14 := by
  obtain ⟨w,hw,hd,he⟩ := DiagonalFrame.normalize h hz
  have hh := lanes h hz
  have hp := positive_width hw (by rw [hd];simp [layer,weight];omega)
    (by rw [hd];simp only;omega)
  rw [he] at hp
  have := period_ledger h hz
  have := wake_parity h hz
  unfold price halfPrice
  omega

theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ price v.1.natAbs W ≤ (P:Int) ∧
      11*W ≤ 2*(P:Int)+14 := by
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hx) hx rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  obtain ⟨hp,hl⟩ := period_width hw hz
  rw [hd] at hp
  exact ⟨_,hwW,layerWidth_even_of_layer_zero hw hz,hp,hl⟩

theorem difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 0 < v.1.natAbs) (he : v.1.natAbs = v.2.natAbs)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    11*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      ≤ 2*(P:Int)+14 := by
  obtain ⟨_,hw,_,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

end LangtonsAnt.OddTransit.Pelagic

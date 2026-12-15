import AtollLedger
import SignedFrame

/-!
# Three units per visit and seventeen units per seam

The bound concerns the difference of extreme levels. No numerical
bound on winding, period, or the number of occupied lanes is assumed.
-/
namespace LangtonsAnt.OddTransit.Atoll
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool}

theorem positive_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) :
    17*layerWidth P r ≤ 3*(P:Int)+24 := by
  by_cases hw : 6 ≤ layerWidth P r
  · have := (ledger h hz hk).half h hz hw (B:=11) (ends h hz hk (by omega))
    have := layerWidth_even_of_layer_zero h hz
    omega
  · have := Wall.half_price h hz
    have := layerWidth_even_of_layer_zero h hz
    omega

theorem splice (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Flint.Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hle : d ≤ n) (hu : (n:Int) ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    6*(a+c)+17*(n-d) ≤ 3*P+20 := by
  have := (ledger h hz hk).gap (botLayer_odd_of_layer_zero h hz)
    (FaceLedger.of_incidence hi) hl hle hu ho he (F:=4) (G:=14) (fun t => range P r t true)
  omega

def halfPrice (W : Int) : Nat := (17*W-19).toNat / 6

def price (k W : Int) : Int :=
  2*(halfPrice W : Int) + 2*((k - halfPrice W)%2)

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0) :
    price (wordDrift P r).1 (layerWidth P r) ≤ (P:Int) ∧
      17*layerWidth P r ≤ 3*(P:Int)+24 := by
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
      17*W ≤ 3*(P:Int)+24 := by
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
    17*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      ≤ 3*(P:Int)+24 := by
  obtain ⟨_,hw,_,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

end LangtonsAnt.OddTransit.Atoll

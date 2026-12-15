import CoralLedger

/-!
# A sixfold period-width inequality for diagonal winding at least three

The winding condition is essential to this argument. One of the
seam obstructions uses the fact that the winding cannot divide two. All inequalities
concern the difference of extreme levels, not the number of levels.
-/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Wall
variable {P : Nat} {r : Nat → Bool}

theorem positive_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 3 ≤ (wordDrift P r).1) :
    6*layerWidth P r ≤ (P:Int)+8 := by
  by_cases hw : 6 ≤ layerWidth P r
  · have := (ledger h hz hk).half h hz hw (B:=4) (ends h hz hk (by omega))
    have := layerWidth_even_of_layer_zero h hz
    omega
  · have := h.four_mul_driftL1_le h.period_pos
    unfold driftL1 at this
    unfold layer weight at hz
    omega

theorem splice (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Flint.Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hle : d ≤ n) (hu : (n:Int) ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    2*(a+c)+6*(n-d) ≤ P+8 := by
  have := (ledger h hz hk).gap (botLayer_odd_of_layer_zero h hz)
    (FaceLedger.of_incidence hi) hl hle hu ho he (F:=1) (G:=5) (fun t => range P r t true)
  omega

theorem period_width (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 3 ≤ (wordDrift P r).1.natAbs) :
    6*layerWidth P r + 2*((wordDrift P r).1%2) ≤ (P:Int)+8 := by
  obtain ⟨w,hw,hd,he⟩ := DiagonalFrame.normalize h hz
  have hp := positive_width hw (by rw [hd];simp [layer,weight];omega)
    (by rw [hd];simp only;omega)
  rw [he] at hp
  have := period_ledger h hz
  have := wake_parity h hz
  have := layerWidth_even_of_layer_zero h hz
  omega

theorem physical_width {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 3 ≤ v.1.natAbs) (he : v.1.natAbs = v.2.natAbs) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧
      6*W + 2*(v.1%2) ≤ (P:Int)+8 := by
  have hn : 0 < v.1.natAbs := by omega
  obtain ⟨w,hw,hd,hwW⟩ :=
    DiagonalFrame.aligned hf h (DiagonalFrame.positive h hn) hn rfl he.symm
  have hz : layer (wordDrift P w) = 0 := by simp [hd,layer,weight];omega
  have hp := period_width hw hz (by rw [hd];simp only;omega)
  rw [hd] at hp
  refine ⟨_,hwW,layerWidth_even_of_layer_zero hw hz,?_⟩
  simp only at hp
  omega

theorem difference {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : 3 ≤ v.1.natAbs) (he : v.1.natAbs = v.2.natAbs)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    6*(DiagonalFrame.transverse v (run s i).pos - DiagonalFrame.transverse v (run s j).pos)
      +2*(v.1%2) ≤ (P:Int)+8 := by
  obtain ⟨_,hw,_,hc⟩ := physical_width hf h hx he
  have := hw.diff hi hj
  omega

end LangtonsAnt.OddTransit.Coral

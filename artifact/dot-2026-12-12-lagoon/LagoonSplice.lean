import LagoonLedger

/-! # Sixfold splice of two-lane wall clocks -/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal RankPorts
variable {P : Nat} {r : Nat → Bool}

theorem splice (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    {M : Nat → Nat} (hi : Flint.Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hle : d ≤ n) (hu : (n:Int) ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    2*(a+c)+6*(n-d) ≤ P+8 := by
  obtain ⟨w,rfl,rfl,_⟩ := TwinWall.choose h hd true 0 (by omega)
  have := (ledger w).gap (TwoCellDiagonal.botLayer_odd h hd) (FaceLedger.of_incidence hi)
    hl hle hu ho he (F:=1) (G:=5) (fun t => range w t true)
  omega

end LangtonsAnt.OddTransit.Lagoon

import DuskChecked
import DuskPay

/-! # Certified lower wall, transverse budget and the 144 endpoint -/
namespace LangtonsAnt.RankPorts.TwinWall.Dusk
open DiagonalFrame
variable {P : Nat} {r : Nat → Bool}

theorem lower (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 9 ≤ layerWidth P r) : 40 ≤ charge P r false 9 :=
  forty_of_check deeper_checked h hd hw

theorem seven (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 16 ≤ layerWidth P r) : 2*(charge P r true 7+40) ≤ P :=
  seven_of_deeper deeper_checked h hd hw

theorem wide (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) :
    4*layerWidth P r+72 ≤ (P:Int) ∧ 16*layerWidth P r+128 ≤ 3*(P:Int) :=
  wide_of_deeper deeper_checked h hd hw

theorem narrow (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hp : P<144) : layerWidth P r ≤ 16 :=
  short_of_deeper deeper_checked h hd hp

theorem edge (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) (hp : P ≤ 144) :
    P=144 ∧ layerWidth P r=18 ∧ charge P r true 9=32 ∧ charge P r false 9=40 :=
  edge_of_check deeper_checked h hd hw hp

theorem six (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    6*layerWidth P r+28 ≤ (P:Int) :=
  six_of_check deeper_checked h hd

theorem gap (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) :
    (P=104 ∧ layerWidth P r=10) ∨ 4*layerWidth P r+72 ≤ (P:Int) :=
  split_of_check deeper_checked h hd

theorem physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 6*W+28 ≤ (P:Int) ∧
      ((P=104 ∧ W=10 ∧ EventuallyStandard s) ∨ 4*W+72 ≤ (P:Int)) :=
  physical_of_check deeper_checked hf h hx hy

end LangtonsAnt.RankPorts.TwinWall.Dusk

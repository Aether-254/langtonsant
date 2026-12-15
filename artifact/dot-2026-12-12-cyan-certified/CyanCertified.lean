import CyanChecked
import CyanProof
import SunsetCertified

/-! # Two-cell translating words and tails through 148 -/
namespace LangtonsAnt.RankPorts.TwinWall.Cyan

theorem checked : Checked 34 :=
  ⟨upper_checked,six_checked,seven_checked,Sunset.lower_checked,deeper_checked⟩

variable {P : Nat} {r : Nat → Bool}

theorem narrow (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hp : P≤148) : layerWidth P r≤16 :=
  checked.narrow (by decide) h hd hp

theorem minimum (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 18≤layerWidth P r) : 152≤P :=
  checked.minimum (by decide) h hd hw

theorem physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) (hp : P≤148) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ W≤16 :=
  checked.physical (by decide) hf h hx hy hp

end LangtonsAnt.RankPorts.TwinWall.Cyan

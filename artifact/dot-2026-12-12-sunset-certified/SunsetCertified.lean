import SunsetChecked
import SunsetSharp
import DuskCertified

/-! # Strict adaptive wall certificate and public support lines -/
namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open DiagonalFrame

theorem checked : Checked := ⟨upper_checked,lower_checked,deeper_checked⟩

variable {P : Nat} {r : Nat → Bool} {A B : Int}

theorem upper (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 10≤layerWidth P r) (ha : charge P r true 9≤35) :
    40≤charge P r true 10 :=
  upper_of_check upper_checked h hd hw ha

theorem edge (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 10≤layerWidth P r) (ha : charge P r true 9≤32) :
    44≤charge P r true 10 :=
  edge_of_check upper_checked h hd hw ha

theorem lower (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 8≤layerWidth P r) : 31≤charge P r false 8 :=
  lower_of_check lower_checked h hd hw

theorem narrow (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hp : P<148) : layerWidth P r≤16 := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  have hw := checked.threshold h hd
  by_cases he : 18≤layerWidth P r
  · have := hw he;omega
  · omega

theorem frontier (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) :
    6*layerWidth P r+40 ≤ (P:Int) ∧
      ((P=104 ∧ layerWidth P r=10) ∨ 136≤P) :=
  checked.frontier h hd

theorem six (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) :
    6*layerWidth P r+40 ≤ (P:Int) :=
  (checked.frontier h hd).1

theorem five (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) :
    5*layerWidth P r+54 ≤ (P:Int) ∧
    (5*layerWidth P r+54=(P:Int) ↔ P=104) ∧
    (P≠104 → 5*layerWidth P r+56 ≤ (P:Int)) :=
  checked.five h hd

theorem optimal (ha : 0≤A) (hs : 3*A≤16*B) (C : Int) :
    (∀ {P : Nat} {r : Nat → Bool}, ConsistentWord P r → wordDrift P r = (2,-2) →
      A*layerWidth P r+C ≤ B*(P:Int)) ↔ C ≤ 104*B-10*A :=
  checked.optimal ha hs C

theorem physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) :
    ∃ W, Exact s T v W ∧ W%2=0 ∧ 6*W+40 ≤ (P:Int) ∧
      ((P=104 ∧ W=10 ∧ EventuallyStandard s) ∨ 136≤P) :=
  checked.physical hf h hx hy

theorem physical_optimal (ha : 0≤A) (hs : 3*A≤16*B) (C : Int) :
    (∀ {s : State} {T P : Nat} {v : Point},
      FiniteSupport s.board → HighwayFrom s T P v → v.1.natAbs=2 → v.2.natAbs=2 →
      ∀ {i j : Nat}, T ≤ i → T ≤ j →
        A*(transverse v (run s i).pos - transverse v (run s j).pos)+C ≤ B*(P:Int)) ↔
      C ≤ 104*B-10*A :=
  checked.physical_optimal ha hs C

end LangtonsAnt.RankPorts.TwinWall.Sunset

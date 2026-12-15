import TwinCertified
import TwinCuts
import WideTwinBridge
import RankedShape

/-! A width-18 tail below 145 has almost no slack between two certified
wall prefixes. -/
namespace LangtonsAnt.RankPorts.Wide144Roster
open Packed

theorem charges {P : Nat} {r : Nat→Bool} (h : ConsistentWord P r)
    (hd : wordDrift P r=(2,-2)) (hp : P≤144) (hw : 18≤layerWidth P r) :
    layerWidth P r=18 ∧ (P=140 ∨ P=144) ∧
    32≤TwinWall.charge P r true 9 ∧ TwinWall.charge P r true 9≤35 ∧
    37≤TwinWall.charge P r false 9 ∧ TwinWall.charge P r false 9≤40 := by
  have hwide := TwinWall.wide h hd hw
  have heven := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  have hpar := TwoCellDiagonal.period_mod_four_eq_zero h hd
  have ha := TwinWall.upper_nine h hd (by omega)
  have hb := TwinWall.lower_nine h hd (by omega)
  have hj := TwinWall.paired_budget h hd (d:=9) (n:=9) (by omega)
  exact ⟨by omega,by omega,ha,by omega,hb,by omega⟩

theorem at_middle (w : WideWord) (hs : w.span=18) :
    compatible (odd 9) (shape (w.front true 9)) (shape (w.front false 9))=true := by
  have hc := compatible_ok (w.strip_legal true 9)
  rw [w.opposite_front true (d:=9) (n:=9) (by omega)] at hc
  exact hc

theorem account_middle (w : WideWord) (hw : w.span=18) (hp : w.P=144) :
    w.cost true 9 false+w.cost false 9 true=37 ∧
    w.cost true 9 true+w.cost false 9 false=35 := by
  constructor
  · simpa [hp,WideWord.money] using w.cost_split true (d:=9) (n:=9) (by omega) false
  · simpa [hp,WideWord.money] using w.cost_split true (d:=9) (n:=9) (by omega) true

theorem complementary_charges (w : WideWord) (hw : w.span=18) :
    TwinWall.charge w.P w.read true 9+TwinWall.charge w.P w.read false 9=w.P/2 := by
  have h₀ := w.cost_split true (d:=9) (n:=9) (by omega) false
  have h₁ := w.cost_split true (d:=9) (n:=9) (by omega) true
  have hp := w.period
  have hPos := w.pos
  simp [WideWord.money] at h₀ h₁
  rw [←w.mass_twin_charge,←w.mass_twin_charge]
  unfold WideWord.mass
  omega

theorem exact_roster {P : Nat} {r : Nat→Bool} (h : ConsistentWord P r)
    (hd : wordDrift P r=(2,-2)) (hp : P≤144) (hw : 18≤layerWidth P r) :
    let upper := TwinWall.charge P r true 9
    let lower := TwinWall.charge P r false 9
    layerWidth P r=18 ∧
      ((P=140 ∧ ((upper=32 ∧ lower=38) ∨ (upper=33 ∧ lower=37))) ∨
        (P=144 ∧ ((upper=32 ∧ lower=40) ∨ (upper=33 ∧ lower=39) ∨
           (upper=34 ∧ lower=38) ∨ (upper=35 ∧ lower=37)))) := by
  obtain ⟨hW,hP,hU0,hU1,hL0,hL1⟩ := charges h hd hp hw
  let w : WideWord := ⟨P,r,h,hd,⟨144,by decide,by decide⟩,hp,0,h.pos_period⟩
  have hspan : w.span=18 := by simp [w,WideWord.span,hW]
  have hSum := complementary_charges w hspan
  change TwinWall.charge P r true 9+TwinWall.charge P r false 9=P/2 at hSum
  dsimp only
  exact ⟨hW, by omega⟩

#print axioms complementary_charges
#print axioms exact_roster
#print axioms charges
#print axioms at_middle
#print axioms account_middle
end LangtonsAnt.RankPorts.Wide144Roster

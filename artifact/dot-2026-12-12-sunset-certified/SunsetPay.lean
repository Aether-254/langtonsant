import SunsetPair
import DuskImpact

/-!
# Coupling the extra upper row to the opposite wall

All prices are for an exact, not necessarily least, translating
period. The upper sweep supplies the same two statements for
arbitrarily long words. The 148 endpoint is a necessary
condition, with no claim that it can actually occur.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open OddTransit
variable {P : Nat} {r : Nat → Bool}

structure Checked : Prop where
  upper : upperSweep.work.good
  lower : lowerProbe.work.good
  dusk : deeper.work.good

/-- Unlike the paired estimate, this loses nothing at adjacent even endpoints. -/
theorem straight (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    {d n : Nat} (hw : (d:Int)+n ≤ layerWidth P r) :
    2*(charge P r true d+charge P r false n+((layerWidth P r).toNat-(d+n))) ≤ P := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true d (by omega)
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hg := w.mass_gap false (show n ≤ w.span-d by omega) (by omega)
  have hm := w.split_mass true (show d+(w.span-d)=w.span by omega)
  simp only [Bool.not_true] at hm
  rw [← w.mass_charge,← w.mass_charge]
  omega

namespace Checked
variable (tab : Checked)

include tab

theorem upper_short (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) (hp : P ≤ 148) :
    33 ≤ charge P r true 9 := by
  by_cases ha : charge P r true 9 ≤ 32
  · have := edge_of_check tab.upper h hd (by omega) ha
    have := lower_of_check tab.lower h hd (by omega)
    have := straight h hd (d:=10) (n:=8) (by omega)
    omega
  · omega

theorem threshold (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) : 148 ≤ P := by
  by_cases hp : P ≤ 148
  · have := tab.upper_short h hd hw hp
    have := forty_of_check tab.dusk h hd (by omega)
    have := paired_budget h hd (d:=9) (n:=9) (by omega)
    have := TwoCellDiagonal.period_mod_four_eq_zero h hd
    omega
  · omega

theorem endpoint (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) (hp : P ≤ 148) :
    P=148 ∧ layerWidth P r=18 ∧
      ((charge P r true 9=33 ∧ charge P r false 9=41) ∨
       (charge P r true 9=34 ∧ charge P r false 9=40)) := by
  have hh := tab.upper_short h hd hw hp
  have hl := forty_of_check tab.dusk h hd (by omega)
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 9 (by omega)
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hq := tab.threshold w.ok w.drift hw
  have ht := paired_budget w.ok w.drift (d:=9) (n:=9) (by omega)
  have he : w.span=18 := by omega
  have hx := w.split_mass true (d:=9) (n:=9) (by omega)
  simp only [Bool.not_true] at hx
  rw [← w.mass_charge,← w.mass_charge]
  rw [← w.mass_charge] at hh hl
  omega

end Checked
end LangtonsAnt.RankPorts.TwinWall.Sunset

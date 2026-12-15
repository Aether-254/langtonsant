import DuskProbe
import TideCertified
import TwinCuts
import FlintTwin

/-!
# Consequences of the additional checked search, conditional throughout

These are implications from a kernel proof of deeper.work.good. The
interpreter preflight is not used as evidence for this hypothesis.
-/
namespace LangtonsAnt.RankPorts.TwinWall
open OddTransit
variable {P : Nat} {r : Nat → Bool}

theorem seven_of_deeper (hv : deeper.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 16 ≤ layerWidth P r) : 2*(charge P r true 7+40) ≤ P := by
  have := paired_budget h hd (d:=7) (n:=9) (by omega)
  have := forty_of_check hv h hd (by omega)
  omega

theorem wide_of_deeper (hv : deeper.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hw : 18 ≤ layerWidth P r) :
    4*layerWidth P r+72 ≤ (P:Int) ∧ 16*layerWidth P r+128 ≤ 3*(P:Int) := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 9 (by omega)
  have ha := forty_of_check hv w.ok w.drift (by omega)
  have hc := upper_nine w.ok w.drift (by omega)
  have := paired_budget w.ok w.drift (d:=9) (n:=9) (by omega)
  constructor
  · omega
  rw [← w.mass_charge] at ha hc
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hp := w.split_mass true (d:=9) (n:=w.span-9) (by omega)
  simp only [Bool.not_true] at hp
  have := w.span_even
  have hx := Tide.splice w.ok (by rw [w.drift];rfl) (by rw [w.drift];decide) w.incidence
    (d:=9) (n:=w.span-9) (by decide) (by omega) (by omega)
    (by decide) (by omega) ha (c:=32) (by omega)
  omega

theorem short_of_deeper (hv : deeper.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hp : P < 144) : layerWidth P r ≤ 16 := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw : 18 ≤ layerWidth P r
  · have := wide_of_deeper hv h hd hw;omega
  · omega

end LangtonsAnt.RankPorts.TwinWall

import CyanPrefix
import SunsetPay

/-!
# Removing the wide two-cell words below an adjustable price

The arithmetic uses the three lower prefixes already available or
included here. At the top coefficient, 36, a charge of 60 or 61 can
only occur against a lower six-cut prefix of charge at most 16. Its
fixed even count lets the twelfth-row test reject just the physically
possible split. No assumption that the period is least is needed.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Cyan
variable {P a : Nat} {r : Nat → Bool}

structure Checked (a : Nat) : Prop where
  ramp : (upper a).work.good
  lowerSix : six.work.good
  lowerSeven : seven.work.good
  lowerEight : Sunset.lowerProbe.work.good
  lowerNine : deeper.work.good

theorem split_twelve (hv : six.work.good) (h : ConsistentWord P r)
    (hd : wordDrift P r=(2,-2)) (hp : P≤152) (hw : 18≤layerWidth P r)
    (hx : 60≤charge P r true 12) :
    charge P r true 12=even P r true 12+31 := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 12 (by omega)
  have hh := six_profile hv w.ok w.drift (by omega)
  have ht := Sunset.straight w.ok w.drift (d:=12) (n:=6) (by omega)
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have := w.span_even
  have := w.period
  have he : w.span=18 := by omega
  have hp' : w.P=152 := by omega
  have hb := hh.2 (by omega)
  rw [even_eq] at hb
  rw [even_eq,← w.mass_charge]
  rw [← w.mass_charge] at hx
  have hm := w.split_mass true (d:=12) (n:=6) (by omega)
  have hc := w.cost_split true (d:=12) (n:=6) (by omega) false
  simp only [Bool.not_true,Bool.not_false,Word.money,Bool.true_beq,Bool.false_eq_true,
    ↓reduceIte,Word.mass] at hm hc
  unfold Word.mass at hx ⊢
  omega

namespace Checked
variable (tab : Checked a)
include tab

theorem narrow (ha : a≤36) (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hp : P≤2*(a+40)) : layerWidth P r≤16 := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw : 18≤layerWidth P r
  · have h₆ := (six_profile tab.lowerSix h hd (by omega)).1
    have h₇ := seven_lower tab.lowerSeven h hd (by omega)
    have h₈ := Sunset.lower_of_check tab.lowerEight h hd (by omega)
    have h₉ := forty_of_check tab.lowerNine h hd (by omega)
    have := Sunset.straight h hd (d:=9) (n:=9) (by omega)
    have := Sunset.straight h hd (d:=10) (n:=8) (by omega)
    have := Sunset.straight h hd (d:=11) (n:=7) (by omega)
    have := Sunset.straight h hd (d:=12) (n:=6) (by omega)
    exact False.elim (reject tab.ramp ha h hd (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (split_twelve tab.lowerSix h hd (by omega) hw))
  · omega

theorem minimum (ha : a≤36) (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 18≤layerWidth P r) : 4*((a+40)/2+1) ≤ P := by
  have := TwoCellDiagonal.period_mod_four_eq_zero h hd
  have ht : ¬ P≤2*(a+40) := fun hp => by have := tab.narrow ha h hd hp;omega
  omega

theorem physical (ha : a≤36) {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) (hp : P≤2*(a+40)) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ W≤16 := by
  obtain ⟨r,hc,hd,he⟩ := DiagonalFrame.aligned hf h (DiagonalFrame.positive h (by omega))
    (by decide : 0<2) hx hy
  exact ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    tab.narrow ha hc hd hp⟩

end Checked
end LangtonsAnt.RankPorts.TwinWall.Cyan

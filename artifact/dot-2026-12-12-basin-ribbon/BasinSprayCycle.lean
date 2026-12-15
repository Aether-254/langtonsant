import BasinSpraySeven
import BasinCycle
import BasinSprayWindows

/-!
# The seven-rate cyclic spoiler account

The two neighbouring physical columns are charged through one common
first-crossing time. The wrap-around column is treated identically.
-/
namespace LangtonsAnt.Basin.Spray
open Ripple.Fibre

variable {s : State} {P T K c : Nat} {v : Point} {j : Int}

theorem seven_labels (tab : Ribbon.Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) (hj : 0≤j) (hj' : j<v.1) :
    6≤bill (chargedLabels s P v 5) j ∧
      (7≤bill (chargedLabels s P v 5) j ∨
       8≤bill (chargedLabels s P v 5) (if j+1=v.1 then 0 else j+1)) := by
  rw [charged_bill,charged_bill]
  rcases dichotomy h hp hv hj hj' with ha|⟨X,r,hm,hs,he,hl⟩
  · omega
  · have hw : (Erased s X).pos.1<X := hs
    have hq := encode hv (hl X (Int.le_refl _)) (six hw (clean s X) he)
    rw [hm] at hq
    refine ⟨by omega,?_⟩
    rcases tab.ladder hw (clean s X) he with ha|hb
    · have := encode hv (hl X (Int.le_refl _)) ha
      rw [hm] at this
      omega
    · have := encode hv (hl (X+1) (by omega)) hb
      rw [step_mod hv hm] at this
      omega

theorem seven_east (tab : Ribbon.Checked) (h : HighwayFrom s 0 P v)
    (hp : 0<P) (hv : 0<v.1) :
    7*v.1.natAbs≤(rankZeroReps P (readColor s)).length+
      5*width v*(dark P (readColor s)).length := by
  rw [←charged_size]
  apply circular
  intro c hc hc'
  rw [show (v.1.natAbs:Int)=v.1 by omega]
  exact seven_labels tab h hp hv hc (by omega)

theorem seven_unrestricted (tab : Ribbon.Checked) (h : HighwayFrom s T P v)
    (hp : 0<P) :
    7*peak v≤(rankZeroReps P (readColor (run s T))).length+
      5*min 9 (peak v)*(dark P (readColor (run s T))).length :=
  orient h hp 7 5 (seven_east tab)

theorem seven_limit (tab : Ribbon.Checked) (h : HighwayFrom s T P v) (hp : 0<P)
    (hk : Grows (volume s) P K) (hc : Grows (initiallyBlack s) P c) :
    7*peak v≤K+5*min 9 (peak v)*c := by
  obtain ⟨A,hA⟩ := hc
  obtain ⟨B,hB⟩ := black_growth h hp
  have hh := hA (A+B) (by omega)
  rw [hB _ (by omega)] at hh
  rw [←Nat.add_left_cancel hh,←(occupied h hp).mp hk]
  exact seven_unrestricted tab h hp

theorem seven_window (tab : Ribbon.Checked) (s : State) (i n : Nat) :
    7*(peak (subPoint (run s (i+n)).pos (run s i).pos)-9)≤
      volume (run s i) n+45*initiallyBlack (run s i) n := by
  rw [run_add]
  apply orient_range 7 45 (run s i) n
  intro u
  rw [←reach_volume]
  exact seven_footprint tab (all_points u n) (drawn u n)

end LangtonsAnt.Basin.Spray

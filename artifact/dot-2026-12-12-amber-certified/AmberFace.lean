import AmberBound
import SwellDensity

/-!
# Charging the stronger upper wall without a period assumption

The twelve-step ramp is read at its eleven-cut checkpoint. Together
with the existing face tag this adds two units to the upper budget.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Amber
open OddTransit Wall TwoCellDiagonal Swell
variable {P : Nat} {r : Nat → Bool}

theorem top_price (w : Word) (hv : ramp.work.good) (hw : 20≤w.span) :
    inward w true 11+40 ≤ w.mass true 11 := by
  by_cases hh : w.mass true 9≤37
  · have hx := floor hv w.ok w.drift (by have := w.span_cast;unfold layerWidth;omega)
      (by rw [←w.mass_charge];omega)
    rw [←w.mass_charge] at hx
    have := Swell.range w true 11
    omega
  · have hx := crest_gap w hw
    change w.mass true 9 + inward w true 11 + _ ≤ w.mass true 11 at hx
    omega

theorem upper_budget (w : Word) (hv : ramp.work.good) (hw : 20≤w.span)
    {n : Nat} (hn : 11≤n) (hu : n≤w.span) (ho : n%2=1) :
    3*n+7+inward w true n ≤ w.mass true n := by
  have := top_price w hv hw
  have := propagate w true (by decide) hn hu (by decide) ho
  omega

namespace Pending
variable (hdusk : deeper.work.good) (hv : ramp.work.good)
include hdusk hv

theorem density (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    {k : Nat} (he : layerWidth P r=20+2*(k:Int)) :
    6*layerWidth P r+44+2*(excess (load P r) k:Int) ≤ (P:Int) ∧
    2*crowded (load P r) k ≤ excess (load P r) k := by
  obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd false 0 (by omega)
  have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  have hb := savings w hdusk (k:=k) (by omega)
  have hu := top_price w hv (by omega)
  have hm := meet w (d:=9+2*k) (n:=11) (by omega) (by decide) (by omega)
  have hc := w.split_mass false (d:=9+2*k) (n:=11) (by omega)
  rw [Bool.not_false] at hc
  refine ⟨?_,two_each w.ok w.drift k⟩
  omega

theorem wide (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 20≤layerWidth P r) : 6*layerWidth P r+44≤(P:Int) := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  obtain ⟨k,hk⟩ : ∃ k : Nat, layerWidth P r=20+2*(k:Int) :=
    ⟨((layerWidth P r-20)/2).toNat,by omega⟩
  have := (density hdusk hv h hd hk).1
  omega

theorem tight (w : Word) (hw : 20≤w.span) (hp : w.P=6*w.span+44)
    {d n : Nat} (hd : 9≤d) (hn : 11≤n) (he : d+n=w.span) (ho : d%2=1) :
    w.mass false d=3*d+9+inward w false d ∧
    w.mass true n=3*n+7+inward w true n ∧
    inward w false d+inward w true n=6 := by
  have := w.span_even
  have := lower_budget w hdusk hd (by omega) ho
  have := Amber.upper_budget w hv hw hn (by omega) (by omega)
  have := meet w (by omega) (by omega) he
  have hc := w.split_mass false he
  rw [Bool.not_false] at hc
  omega

theorem endpoints (w : Word) (hw : 20≤w.span) (hp : w.P=6*w.span+44) :
    (w.mass false 9=40 ∨ w.mass false 9=41) ∧ (w.mass true 9=38 ∨ w.mass true 9=39) ∧
    42≤w.mass true 11 ∧ w.mass true 11≤45 := by
  have hs := w.span_cast
  have he := w.span_even
  have hl := (tight hdusk hv w hw hp (d:=9) (n:=w.span-9)
    (by decide) (by omega) (by omega) (by decide)).1
  have hu := (tight hdusk hv w hw hp (d:=w.span-11) (n:=11)
    (by omega) (by decide) (by omega) (by omega)).2.1
  have ha := forty_of_check hdusk w.ok w.drift (by unfold layerWidth;omega)
  rw [← w.mass_charge] at ha
  have := Swell.range w false 9
  have := Swell.range w true 11
  have hh := crest_gap w hw
  change w.mass true 9 + inward w true 11 + _ ≤ w.mass true 11 at hh
  have hg := w.mass_pair_gap true (by decide : 9≤11) (by omega) (by decide) (by decide)
  have h₉ : 38≤w.mass true 9 := by
    by_cases hc : w.mass true 9≤37
    · have hx := floor hv w.ok w.drift (by unfold layerWidth;omega)
        (by rw [←w.mass_charge];omega)
      rw [←w.mass_charge] at hx;omega
    · omega
  omega

end Pending
end LangtonsAnt.RankPorts.TwinWall.Amber

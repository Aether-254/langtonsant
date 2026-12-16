import AmberPrefix

/-!
# The same ramp raises the period floor and the wide-wall price

Only the upper sweep is new. The lower six-, seven-, eight- and
nine-cut floors are read from the certified prerequisites.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Amber
variable {P : Nat} {r : Nat → Bool}

theorem floor (hv : ramp.work.good)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 11≤layerWidth P r) (hc : charge P r true 9≤37) :
    47≤charge P r true 11 := by
  by_cases hk : 46 < charge P r true 11
  · omega
  have hm : charge P r true 10+1≤charge P r true 11 := by
    obtain ⟨w,rfl,rfl,_,_,_⟩ := choose h hd true 0 (by omega)
    have hs : (w.span:Int)=layerWidth w.P w.read := w.span_cast
    rw [←w.mass_charge,←w.mass_charge]
    have := w.mass_gap true (d:=10) (n:=11) (by decide) (by omega)
    omega
  have := (eleven hv h hd hw hc (by omega) (by omega)).1
  omega

namespace Pending
variable (tab : Cyan.Checked 34) (hv : ramp.work.good)
include tab hv

theorem narrow (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hp : P≤152) : layerWidth P r≤16 := by
  have := TwoCellDiagonal.layerWidth_even_of_layer_zero h (by rw [hd];rfl)
  by_cases hw : 18≤layerWidth P r
  · have h₆ := (Cyan.six_profile tab.lowerSix h hd (by omega)).1
    have h₇ := Cyan.seven_lower tab.lowerSeven h hd (by omega)
    have h₈ := Sunset.lower_of_check tab.lowerEight h hd (by omega)
    have h₉ := forty_of_check tab.lowerNine h hd (by omega)
    have := Sunset.straight h hd (d:=9) (n:=9) (by omega)
    have := Sunset.straight h hd (d:=10) (n:=8) (by omega)
    have := Sunset.straight h hd (d:=11) (n:=7) (by omega)
    have := Sunset.straight h hd (d:=12) (n:=6) (by omega)
    exact False.elim (reject hv h hd (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (Cyan.split_twelve tab.lowerSix h hd (by omega) hw))
  · omega

theorem minimum (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 18≤layerWidth P r) : 156 ≤ P := by
  have := TwoCellDiagonal.period_mod_four_eq_zero h hd
  have ht : ¬ P≤152 := fun hp => by have := narrow tab hv h hd hp;omega
  omega

theorem physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) (hp : P≤152) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ W≤16 := by
  obtain ⟨r,hc,hd,he⟩ := DiagonalFrame.aligned hf h (DiagonalFrame.positive h (by omega))
    (by decide : 0<2) hx hy
  exact ⟨_,he,TwoCellDiagonal.layerWidth_even_of_layer_zero hc (by rw [hd];rfl),
    narrow tab hv hc hd hp⟩

end Pending
end LangtonsAnt.RankPorts.TwinWall.Amber

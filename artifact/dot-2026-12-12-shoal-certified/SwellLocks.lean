import SwellPath
import CyanProof

/-! # A fixed upper prefix for every wide contact -/
namespace LangtonsAnt.RankPorts.TwinWall.Swell
open OddTransit Wall TwoCellDiagonal Sunset
variable (w : Word)

structure Ends : Prop where
  lower : w.mass false 9=40 ∨ w.mass false 9=41
  upper : 35≤w.mass true 9 ∧ w.mass true 9≤37
  ten : w.mass true 10≤42
  eleven : 40≤w.mass true 11 ∧ w.mass true 11≤43

theorem end_bounds (tab : Sunset.Checked) (cyan : Cyan.Checked 34)
    (hp : Contact w) : Ends w := by
  have hw := hp.1
  have hs := w.span_cast
  have he := w.span_even
  have hl := (profile w tab hp (d:=9) (n:=w.span-9)
    (by decide) (by omega) (by omega) (by decide)).1
  have hu := (profile w tab hp (d:=w.span-11) (n:=11)
    (by omega) (by decide) (by omega) (by omega)).2.1
  have ha := forty_of_check tab.dusk w.ok w.drift (by unfold layerWidth;omega)
  rw [← w.mass_charge] at ha
  have h₁ := range w false 9
  have h₂ := range w true 11
  have hh := crest_gap w hw
  change w.mass true 9 + inward w true 11 + _ ≤ w.mass true 11 at hh
  have hg := w.mass_pair_gap true (by decide : 9≤11) (by omega) (by decide) (by decide)
  have hk := w.mass_gap true (by decide : 10≤11) (by omega)
  have h₉ : 35≤w.mass true 9 := by
    by_cases hc : w.mass true 9≤34
    · have hx := Cyan.eleven cyan.ramp w.ok w.drift (by unfold layerWidth;omega)
        (by rw [← w.mass_charge];omega) (by rw [← w.mass_charge];omega)
        (by rw [← w.mass_charge];omega)
      rw [← w.mass_charge] at hx
      omega
    · omega
  have h₁₁ : 40≤w.mass true 11 := by
    by_cases hc : w.mass true 9≤35
    · have hx := upper_of_check tab.upper w.ok w.drift (by unfold layerWidth;omega)
        (by rw [← w.mass_charge];omega)
      rw [← w.mass_charge] at hx
      omega
    · omega
  constructor <;> omega

theorem at_twenty (tab : Sunset.Checked) (cyan : Cyan.Checked 34)
    (hp : Contact w) (hw : w.span=20) :
    w.mass false 9=40 ∧ w.mass true 9=36 ∧ w.mass true 11=40 ∧
      visits w.P w.read (topLayer w.P w.read-10)=4 := by
  have hs := w.span_cast
  obtain ⟨hl,hu,hg,hv⟩ := end_bounds w tab cyan hp
  have hf := w.split_mass false (d:=9) (n:=11) (by omega)
  rw [Bool.not_false] at hf
  have hh := w.mass_gap true (by decide : 10≤11) (by omega)
  have hk := w.mass_pair_gap true (by decide : 9≤11) (by omega) (by decide) (by decide)
  have he := hp.2
  have h₉ : 36≤w.mass true 9 := by
    by_cases hc : w.mass true 9≤35
    · have hx := upper_of_check tab.upper w.ok w.drift (by unfold layerWidth;omega)
        (by rw [← w.mass_charge];omega)
      rw [← w.mass_charge] at hx
      omega
    · omega
  have ha := w.charge_pair true (k:=10) (by decide) (by omega)
  change w.mass true 11=w.mass true 9+visits w.P w.read (topLayer w.P w.read-10) at ha
  omega

/-- Every intervening odd row is paid exactly; its visit count is at most ten. -/
theorem tight (tab : Sunset.Checked) (hp : Contact w)
    {d : Nat} (hd : 10≤d) (hn : d+12≤w.span) (he : d%2=0) :
    let t := w.layerAt false d
    visits w.P w.read t=Lagoon.ticket w t false+Lagoon.ticket w t true ∧
    4≤visits w.P w.read t ∧ visits w.P w.read t≤10 := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+1 := ⟨d-1,by omega⟩
  have hs := w.span_cast
  obtain ⟨hl,_,hm⟩ := profile w tab hp (d:=k) (n:=w.span-k)
    (by omega) (by omega) (by omega) (by omega)
  have hu := (profile w tab hp (d:=k+2) (n:=w.span-(k+2))
    (by omega) (by omega) (by omega) (by omega)).1
  have ht : inward w true (w.span-k) =
      Lagoon.ticket w (w.layerAt false (k+1)) false := by
    rw [inward,show w.layerAt true (w.span-k-1)=w.layerAt false (k+1)
      by simp [Word.layerAt];omega]
    rfl
  rw [ht] at hm
  have hx := w.charge_pair false (k:=k+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,show k+1+1=k+2 by omega] at hx
  change w.mass false (k+2)=3*(k+2)+9+Lagoon.ticket w (w.layerAt false (k+1)) true at hu
  have hy := Lagoon.range w (w.layerAt false (k+1)) true
  have hz := Lagoon.range w (w.layerAt false (k+1)) false
  have hp' := w.mass_pair_gap false (d:=k) (n:=k+2)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only
  omega

end LangtonsAnt.RankPorts.TwinWall.Swell

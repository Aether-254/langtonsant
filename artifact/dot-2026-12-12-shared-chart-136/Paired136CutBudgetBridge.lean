import Paired136CutBudget
import WideSeamReserve
import WideTwinBridge
import TwinCertified

namespace LangtonsAnt.RankPorts.Paired136CutBudget
open Packed Wide136Sight
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem period136_width14_dead {t : Atlas}
    (hcharts : ∀ s, Paired136Chart.CoverSide t s)
    (hfull : ∀ s, verify t 14 s 12 start=true)
    (w : WideWord) (hH : w.horizon = horizon) (hP : w.P=136) (hw : w.span=14) :
    False := by
  have hmass := w.odd_window_reserve true (q:=7) (by decide) (by omega)
  simp only [Bool.not_true, hP] at hmass
  have hsplit : w.mass true 7≤quotaAt 14 true ∨ w.mass false 7≤quotaAt 14 false := by
    change w.mass true 7≤34 ∨ w.mass false 7≤33
    omega
  rcases hsplit with htop|hbot
  · obtain ⟨k,hk,hcut⟩ := WideBand.seam w true
    let z := WideBand.recut w k hk
    obtain ⟨f,hor⟩ := z.view_order true
    exact dead (by decide) (hcharts false) (hfull true) z hH hP (by decide) hw f hcut hor htop
      (fun _ h₀ h₁ h₂ => z.cross_four true h₀ h₁ h₂)
  · obtain ⟨k,hk,hcut⟩ := WideBand.seam w false
    let z := WideBand.recut w k hk
    obtain ⟨f,hor⟩ := z.view_order false
    exact dead (by decide) (hcharts true) (hfull false) z hH hP (by decide) hw f hcut hor hbot
      (fun _ h₀ h₁ h₂ => z.cross_four false h₀ h₁ h₂)

theorem period136_width16_dead {t : Atlas}
    (hchart : Paired136Chart.CoverSide t false)
    (hupper : verify t 16 true 11 start=true)
    (w : WideWord) (hH : w.horizon = horizon) (hP : w.P=136) (hw : w.span=16) :
    False := by
  have hn := w.lower_nine TwinWall.lower_checked (by omega)
  have htop := w.top_seven_of_lower_nine (by omega) hn
  have hcap : w.mass true 7≤quotaAt 16 true := by
    rw [hP] at htop
    change w.mass true 7≤31
    omega
  obtain ⟨k,hk,hcut⟩ := WideBand.seam w true
  let z := WideBand.recut w k hk
  obtain ⟨f,hor⟩ := z.view_order true
  exact dead (by decide) hchart hupper z hH hP (by decide) hw f hcut hor hcap
    (fun _ h₀ h₁ h₂ => z.cross_four true h₀ h₁ h₂)

theorem width136_of_14_and_16 {t : Atlas}
    (hcharts : ∀ s, Paired136Chart.CoverSide t s)
    (h14 : ∀ s, verify t 14 s 12 start=true)
    (h16 : verify t 16 true 11 start=true)
    {w : Nat→Bool} (hc : ConsistentWord 136 w) (hd : wordDrift 136 w=(2,-2)) :
    layerWidth 136 w≤13 := by
  let u : WideWord := ⟨136,w,hc,hd,horizon,by decide,0,hc.period_pos⟩
  have hwide := TwinWall.width_le_sixteen hc hd (by decide : 136<140)
  have hs : u.span ≤ 13 := by
    have he := u.span_even
    have hb : u.span≤16 := by
      change (layerWidth 136 w).toNat≤16
      omega
    by_cases ht : 14≤u.span
    · have hr : u.span=14 ∨ u.span=16 := by omega
      rcases hr with hh|hh
      · exact False.elim (period136_width14_dead hcharts h14 u rfl rfl hh)
      · exact False.elim (period136_width16_dead (hcharts false) h16 u rfl rfl hh)
    · omega
  change (layerWidth 136 w).toNat ≤ 13 at hs
  omega

#print axioms period136_width14_dead
#print axioms period136_width16_dead
#print axioms width136_of_14_and_16
end LangtonsAnt.RankPorts.Paired136CutBudget

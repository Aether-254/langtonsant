import Paired140CutBudget
import WideSeamReserve
import TwinCertified

namespace LangtonsAnt.RankPorts.Paired140CutBudget
open Packed Wide140Sight
set_option maxHeartbeats 20000000

private theorem dead_on_side {t : Atlas} {m N : Nat} {s : Bool} (hN : N≤13)
    (hchart : Paired140Chart.CoverSide t (!s)) (hfull : verify t m s N start=true)
    (w : WideWord) (hH : w.horizon=horizon) (hp : w.P=140)
    (hFloor : 14≤m) (hw : w.span=m) (hb : w.mass s 7≤quotaAt m s) : False := by
  obtain ⟨k,hk,hcut⟩ := WideBand.seam w s
  let z := WideBand.recut w k hk
  obtain ⟨f,hor⟩ := z.view_order s
  exact dead hN hchart hfull z hH hp hFloor hw f hcut hor hb
    (fun _ h₀ h₁ h₂ => z.cross_four s h₀ h₁ h₂)

theorem upper_budget {m : Nat} (w : WideWord) (hp : w.P=140)
    (hw : w.span=m) (hm : m=16 ∨ m=18) : w.mass true 7≤quotaAt m true := by
  have hs : (w.span : Int)=layerWidth w.P w.read := w.span_cast
  have hmin : 16≤w.span := by rcases hm with rfl|rfl <;> omega
  have ht := TwinWall.lower_nine w.ok w.drift (by rw [←hs];omega)
  have hb := TwinWall.paired_budget w.ok w.drift (d:=7) (n:=9) (by rw [←hs];omega)
  rw [← w.mass_twin_charge,←w.mass_twin_charge] at hb
  rw [← w.mass_twin_charge] at ht
  rw [←hs,Int.toNat_natCast,hw,hp] at hb
  rcases hm with rfl|rfl
  · change w.mass true 7≤33
    omega
  · change w.mass true 7≤29
    omega

theorem checked_span {t : Atlas}
    (hchart : ∀ s, Paired140Chart.CoverSide t s)
    (h14t : verify t 14 true 12 start=true) (h14b : verify t 14 false 12 start=true)
    (h16 : verify t 16 true 13 start=true) (h18 : verify t 18 true 11 start=true)
    {r : Nat→Bool} (h : ConsistentWord 140 r) (hd : wordDrift 140 r=(2,-2)) :
    layerWidth 140 r≤13 := by
  let w : WideWord := ⟨140,r,h,hd,horizon,by decide,0,h.pos_period⟩
  have hs := w.span_cast
  have he := w.span_even
  apply Classical.byContradiction
  intro hl
  have hW : (w.span:Int)=layerWidth 140 r := hs
  have hle : w.span≤18 := by
    by_cases hsm : 18≤layerWidth 140 r
    · have hHi := TwinWall.wide h hd hsm
      omega
    · omega
  have hCases : w.span=14 ∨ w.span=16 ∨ w.span=18 := by omega
  rcases hCases with hw|hw|hw
  · have hb := w.odd_window_reserve true (q:=7) (by decide) (by omega)
    have hPW : w.P=140 := rfl
    simp only [hw, Bool.not_true, hPW] at hb
    change w.mass true 7+w.mass false 7≤70 at hb
    by_cases ht : w.mass true 7≤35
    · exact dead_on_side (by decide) (hchart false) h14t w rfl rfl (by decide) hw ht
    · have hb' : w.mass false 7≤34 := by omega
      exact dead_on_side (by decide) (hchart true) h14b w rfl rfl (by decide) hw hb'
  · exact dead_on_side (by decide) (hchart false) h16 w rfl rfl (by decide) hw
      (upper_budget w rfl hw (.inl rfl))
  · exact dead_on_side (by decide) (hchart false) h18 w rfl rfl (by decide) hw
      (upper_budget w rfl hw (.inr rfl))

#print axioms upper_budget
#print axioms checked_span
end LangtonsAnt.RankPorts.Paired140CutBudget

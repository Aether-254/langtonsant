import WideExact128Bridge
import WideSeamReserve
import WideExact132W14Work

namespace LangtonsAnt.RankPorts
open Packed WideSight
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem width132_of_narrow_checks {t : Atlas}
    (hcheap : ∀ s, (Query.mk s true).verify 7 start=true)
    (htop : (Query.mk true false).verify 13 start=true)
    (hchart : WideChart.TopCover t)
    (h14 : WideExact132W14.verify t 11 start=true)
    {w : Nat→Bool} (hc : ConsistentWord 132 w) (hd : wordDrift 132 w=(2,-2))
    (hu : layerWidth 132 w≤14) : layerWidth 132 w≤13 := by
  let u : WideWord := ⟨132,w,hc,hd,horizon,by decide,0,hc.period_pos⟩
  have hs : u.span≤14 := by
    change (layerWidth 132 w).toNat≤14
    omega
  by_cases hsmall : u.span≤13
  · change (layerWidth 132 w).toNat≤13 at hsmall
    omega
  exfalso
  have hW : u.span = 14 := by omega
  have ha : Cover := by
    apply verified_cover _ hcheap
    intro s; cases s <;> decide +kernel
  by_cases ht : u.mass true 7≤34
  · obtain ⟨j,hj,hcut⟩ := WideBand.seam u true
    obtain ⟨f,hor⟩ := (WideBand.recut u j hj).view_order true
    exact wide_top_only_dead ha htop (WideBand.recut u j hj) rfl
      (show 14≤u.span by omega) f hcut hor ht
  · have hb : u.mass false 7≤31 := by
      have hr := u.seven_below_top (by omega) (by omega : 34 < u.mass true 7)
      have hP : u.P = 132 := rfl
      omega
    obtain ⟨j,hj,hcut⟩ := WideBand.seam u false
    obtain ⟨f,hor⟩ := (WideBand.recut u j hj).view_order false
    exact WideExact132W14.dead ha hchart h14 (WideBand.recut u j hj) rfl rfl
      hW f hcut hor hb


#print axioms width132_of_narrow_checks
end LangtonsAnt.RankPorts

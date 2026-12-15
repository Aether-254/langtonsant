import SharedAtlas136
import Paired140Chart
import Paired144Chart

namespace LangtonsAnt.RankPorts.SharedChart
open Packed

theorem from136_to140 {t : Atlas} {s : Bool}
    (hroot : marked t s 0 0 0 (shape empty)=true)
    (hcheck : Paired136Chart.verify t s 11 start=true) :
    Paired140Chart.CoverSide t s := by
  intro w _ _ f d hd hm
  obtain ⟨h,hh⟩ := universal_cover hroot hcheck w f d hd hm
  exact ⟨by omega,hh⟩

theorem from136_to144 {t : Atlas} {s : Bool}
    (hroot : marked t s 0 0 0 (shape empty)=true)
    (hcheck : Paired136Chart.verify t s 11 start=true) :
    Paired144Chart.CoverSide t s := by
  intro w _ _ f d hd hm
  obtain ⟨h,hh⟩ := universal_cover hroot hcheck w f d hd hm
  exact ⟨by omega,hh⟩

#print axioms from136_to140
#print axioms from136_to144
end LangtonsAnt.RankPorts.SharedChart

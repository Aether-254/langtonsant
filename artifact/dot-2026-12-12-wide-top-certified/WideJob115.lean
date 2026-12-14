import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob115 : ((((r2).drop 1).step).drop 2).good :=
  l

end LangtonsAnt.RankPorts.WideSight

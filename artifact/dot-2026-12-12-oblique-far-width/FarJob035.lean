import FarWork

namespace LangtonsAnt.RankPorts.Far
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem FarJob035 : ((((((((((((((((((southTopWork).step).take 1).step).drop 1).step).drop 2).take 1).step).drop 1).step).take 1).step).drop 1).step).take 3).drop 1).take 1).good :=
  l

end LangtonsAnt.RankPorts.Far

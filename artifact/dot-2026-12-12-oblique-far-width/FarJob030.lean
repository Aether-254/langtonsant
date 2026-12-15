import FarWork

namespace LangtonsAnt.RankPorts.Far
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem FarJob030 : ((((((((((((((((((((southTopWork).step).take 1).step).drop 1).step).drop 2).take 1).step).take 1).step).drop 1).step).drop 1).step).drop 1).drop 1).step).drop 4).drop 2).good :=
  (b 1 (d (b 2 l l)) l)

end LangtonsAnt.RankPorts.Far

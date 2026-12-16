import CacheLayer136d7

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem L136J483Single03_good : ((((((((((((cache_1_1_1_1_23_5_0).take 93).take 46).take 23)).take 11).take 5)).drop 1).drop 1).drop 1).take 1).good := by decide +kernel

end LangtonsAnt.RankPorts.ChartWork

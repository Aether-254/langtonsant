import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob072 : (((((((((((((((((((((lowerWork).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).drop 3).take 1).step).drop 34).take 17).take 8).take 4).take 2).drop 1).step).take 7).good :=
  (b 3 l l)

end LangtonsAnt.RankPorts.TwinWall

import TwinSearch

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TwinJob036 : (((((((((((((lowerWork).drop 1).step).take 2).drop 1).step).take 1).step).drop 19).drop 9).drop 5).drop 2).drop 1).good :=
  (b 1 (d (b 1 (d l) (b 1 (d l) (d l)))) (d (b 2 (b 1 (d l) (d l)) (b 1 (d l) (d l)))))

end LangtonsAnt.RankPorts.TwinWall

import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob044 : (((((((((((upper 34).work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).take 6).good :=
  (b 3 l (b 1 l (b 1 l (d (b 19 (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))))))))


theorem CyanJob045 : (((((((((((upper 34).work).drop 1).step).take 2).drop 1).step).drop 1).step).take 12).drop 6).good :=
  (b 3 (b 1 (d (b 9 (b 4 l (b 2 l l)) (b 4 l l))) l) l)


theorem CyanJob046 : ((((((((((upper 34).work).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).good :=
  (b 6 l l)


theorem CyanJob047 : (((((upper 34).work).drop 1).step).drop 2).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Cyan

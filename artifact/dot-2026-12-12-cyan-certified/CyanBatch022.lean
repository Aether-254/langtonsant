import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob022 : (((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 48).drop 24).good :=
  (b 12 (b 6 (b 3 (b 1 l (b 1 l l)) l) (b 3 (b 1 l l) l)) (b 6 (b 3 l l) (b 3 l l)))


theorem CyanJob023 : ((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).take 12).good :=
  (b 6 (b 3 l l) (b 3 (b 1 l (b 1 l l)) l))


theorem CyanJob024 : (((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).take 6).good :=
  (b 3 l l)


theorem CyanJob025 : ((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).take 3).good :=
  l


theorem CyanJob026 : (((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).take 1).good :=
  l


theorem CyanJob027 : ((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).take 1).good :=
  l


theorem CyanJob028 : (((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).take 1).good :=
  (d (b 4 l l))


theorem CyanJob029 : (((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).take 3).good :=
  l

end LangtonsAnt.RankPorts.TwinWall.Cyan

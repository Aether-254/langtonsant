import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob030 : ((((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 3).take 2).good :=
  l


theorem CyanJob031 : (((((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 3).drop 2).take 1).good :=
  l


theorem CyanJob032 : ((((((((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 3).drop 2).drop 1).step).step).take 2).good :=
  (b 1 (d (b 4 l l)) l)


theorem CyanJob033 : (((((((((((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 3).drop 2).drop 1).step).step).drop 2).take 1).step).take 31).good :=
  (b 15 (b 7 (b 3 l l) (b 4 l (b 2 l (b 1 l (d l))))) (b 8 (b 4 l l) (b 4 l l)))


theorem CyanJob034 : (((((((((((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 3).drop 2).drop 1).step).step).drop 2).take 1).step).drop 31).good :=
  (b 16 (b 8 (b 4 l (b 2 (b 1 (d (b 2 l l)) l) l)) (b 4 l l)) (b 8 (b 4 (b 2 l l) l) (b 4 l (b 2 l (b 1 l (d (b 2 l l)))))))


theorem CyanJob035 : (((((((((((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).drop 1).step).drop 3).drop 2).drop 1).step).step).drop 2).drop 1).good :=
  l


theorem CyanJob036 : ((((((((((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).take 24).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 2).good :=
  (b 1 l (d (b 3 l l)))


theorem CyanJob037 : (((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 48).drop 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 l l))

end LangtonsAnt.RankPorts.TwinWall.Cyan

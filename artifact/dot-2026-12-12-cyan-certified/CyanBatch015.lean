import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob015 : ((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).take 1).good :=
  (d (b 20 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))))


theorem CyanJob016 : ((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).take 26).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l (b 2 l l))) (b 6 (b 3 l l) (b 3 l l)))


theorem CyanJob017 : ((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 26).good :=
  (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))


theorem CyanJob018 : (((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).take 2).good :=
  (b 1 (d l) (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 (b 1 l l) (b 1 l l))))))


theorem CyanJob019 : ((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).take 1).good :=
  l


theorem CyanJob020 : (((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).take 1).good :=
  (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 (b 1 l (b 1 l (d (b 2 l l)))) (b 1 l (b 1 (d l) l))) (b 3 (b 1 l (b 1 l (d (b 2 l (b 1 l l))))) (b 1 l (b 1 (d (b 2 l l)) l))))))


theorem CyanJob021 : (((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 48).take 24).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))

end LangtonsAnt.RankPorts.TwinWall.Cyan

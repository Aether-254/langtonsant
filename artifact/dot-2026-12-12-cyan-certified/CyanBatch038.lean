import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob038 : ((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).good :=
  (d (b 2 l l))


theorem CyanJob039 : ((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 19).good :=
  (b 9 (b 4 l (b 2 l l)) (b 5 (b 2 l l) (b 2 l (b 1 (d (b 2 l l)) l))))


theorem CyanJob040 : (((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 19).take 9).good :=
  (b 4 (b 2 (b 1 l (d (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))) l) (b 2 (b 1 (d (b 4 (b 2 l l) l)) l) (b 1 (d (b 4 l l)) l)))


theorem CyanJob041 : (((((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 19).drop 9).good :=
  (b 5 l (b 2 l (b 1 l (b 1 l (d (b 2 (b 1 (d (b 3 l l)) l) (b 1 l (d (b 4 l (b 2 l l))))))))))


theorem CyanJob042 : ((((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).good :=
  (d (b 8 (b 4 (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 4 l (b 2 l l)))))) l) (b 4 l (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))))


theorem CyanJob043 : ((((((((upper 34).work).drop 1).step).take 2).drop 1).step).take 1).good :=
  (d (b 12 (b 6 (b 3 l l) l) (b 6 (b 3 l l) (b 3 l l))))

end LangtonsAnt.RankPorts.TwinWall.Cyan

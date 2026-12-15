import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob000 : ((((((((upper 34).work).take 1).step).take 8).take 4).take 2).take 1).good :=
  l


theorem CyanJob001 : ((((((((((upper 34).work).take 1).step).take 8).take 4).take 2).drop 1).step).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l l))))


theorem CyanJob002 : ((((((((((upper 34).work).take 1).step).take 8).take 4).take 2).drop 1).step).drop 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 (b 1 l l) (b 2 l (b 1 l (d (b 2 l (b 1 l (b 1 (d (b 5 (b 2 l l) (b 3 l l))) l)))))))))


theorem CyanJob003 : ((((((((((upper 34).work).take 1).step).take 8).take 4).drop 2).take 1).step).take 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l l))))


theorem CyanJob004 : ((((((((((upper 34).work).take 1).step).take 8).take 4).drop 2).take 1).step).drop 25).good :=
  (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l (b 2 l (b 1 l (d (b 2 l (b 1 l (b 1 (d (b 5 (b 2 l l) (b 3 l l))) l)))))))))


theorem CyanJob005 : ((((((((upper 34).work).take 1).step).take 8).take 4).drop 2).drop 1).good :=
  l


theorem CyanJob006 : (((((((upper 34).work).take 1).step).take 8).drop 4).take 2).good :=
  (b 1 l (d (b 5 (b 2 l l) (b 2 (b 1 (d (b 3 l l)) l) (b 1 l (b 1 (d (b 3 l l)) (d (b 4 l (b 2 (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l) l)))))))))

end LangtonsAnt.RankPorts.TwinWall.Cyan

import CyanSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem CyanJob007 : (((((((upper 34).work).take 1).step).take 8).drop 4).drop 2).good :=
  (b 1 (d (b 4 (b 2 (b 1 l (d (b 5 (b 2 l l) l))) (b 1 l (d l))) (b 2 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))) l)


theorem CyanJob008 : (((((((upper 34).work).take 1).step).drop 8).take 4).take 2).good :=
  (b 1 l (d (b 4 (b 2 (b 1 l (d (b 5 (b 2 l l) l))) l) (b 2 (b 1 l (d l)) (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))))))


theorem CyanJob009 : (((((((upper 34).work).take 1).step).drop 8).take 4).drop 2).good :=
  (b 1 (d (b 5 (b 2 l (b 1 l (b 1 l (d (b 3 l l))))) (b 2 l (b 1 (d (b 3 l l)) (b 1 l (d (b 4 l (b 2 l (b 1 (d (b 6 (b 3 l l) (b 3 l l))) l))))))))) l)


theorem CyanJob010 : ((((((upper 34).work).take 1).step).drop 8).drop 4).good :=
  (b 2 l l)


theorem CyanJob011 : (((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).take 2).good :=
  (b 1 l (d (b 6 (b 3 l l) (b 3 l l))))


theorem CyanJob012 : ((((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).drop 2).take 1).good :=
  l


theorem CyanJob013 : (((((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).take 1).good :=
  (d (b 15 (b 7 (b 3 (b 1 l (b 1 l l)) (b 2 l l)) (b 4 l (b 2 l l))) (b 7 (b 3 l l) (b 4 l l))))


theorem CyanJob014 : (((((((((((((upper 34).work).drop 1).step).take 2).take 1).step).take 5).drop 2).drop 1).drop 1).step).take 2).good :=
  (b 1 (d (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l)))) (d (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 2 l l)))))

end LangtonsAnt.RankPorts.TwinWall.Cyan

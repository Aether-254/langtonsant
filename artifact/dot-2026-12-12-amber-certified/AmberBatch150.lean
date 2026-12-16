import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob150 : (((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).drop 1).step).drop 9).good :=
  (b 4 (b 2 l l) (b 2 l l))


theorem AmberJob151 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).take 19).take 9).good :=
  (b 4 (b 2 l l) (b 2 (b 1 l l) (b 1 l (b 1 l (d l)))))


theorem AmberJob152 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).take 19).drop 9).take 5).good :=
  (b 2 l l)


theorem AmberJob153 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).take 19).drop 9).drop 5).good :=
  (b 2 (b 1 (d (b 9 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) l) (b 1 l (b 1 l (d (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))))))


theorem AmberJob154 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).take 5).take 2).good :=
  (b 1 (d (b 7 (b 3 l (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))) l)


theorem AmberJob155 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).take 5).drop 2).take 1).good :=
  l


theorem AmberJob156 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).take 5).drop 2).drop 1).good :=
  (b 1 (d (b 21 (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 10 (b 5 (b 2 l l) (b 2 l l)) (b 5 (b 2 l l) (b 3 l l))))) l)


theorem AmberJob157 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).take 39).drop 19).take 10).drop 5).take 2).good :=
  (b 1 l (d (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l)))))

end LangtonsAnt.RankPorts.TwinWall.Amber

import AmberSchedule

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem AmberJob164 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).take 5).drop 2).drop 1).good :=
  (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (d (b 4 (b 2 l l) l)))


theorem AmberJob165 : ((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).take 2).take 1).step).take 32).good :=
  (b 16 (b 8 (b 4 (b 2 l (b 1 (d l) l)) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))))


theorem AmberJob166 : ((((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).take 2).take 1).step).drop 32).good :=
  (b 16 (b 8 (b 4 (b 2 l l) (b 2 l l)) (b 4 (b 2 l l) (b 2 l l))) (b 8 (b 4 (b 2 l l) l) (b 4 (b 2 l (b 1 l l)) l)))


theorem AmberJob167 : ((((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).take 2).drop 1).good :=
  (d (b 4 l l))


theorem AmberJob168 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).drop 9).drop 5).drop 2).good :=
  (b 1 (d (b 8 (b 4 l l) (b 4 l l))) l)


theorem AmberJob169 : (((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).take 10).good :=
  (b 5 l (b 2 l (b 1 l (b 1 l (d (b 5 (b 2 l l) l))))))


theorem AmberJob170 : ((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).take 5).good :=
  (b 2 l (b 1 l (b 1 l (d (b 2 l (b 1 l l))))))


theorem AmberJob171 : (((((((((((((((((((ramp.work).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).take 2).good :=
  (b 1 l (d l))

end LangtonsAnt.RankPorts.TwinWall.Amber

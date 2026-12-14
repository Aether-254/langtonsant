import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob080 : (((((((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).drop 1).step).drop 6).take 3).take 1).good :=
  (d (b 113 (b 56 (b 28 (b 14 (b 7 (b 3 l l) (b 3 l (b 2 l l))) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))) (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l (b 2 l l)))))) (b 57 (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l (b 2 (b 1 l (d l)) l))))) (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 l l) (b 7 (b 3 l l) (b 4 l l)))))))

end LangtonsAnt.RankPorts.WideSight

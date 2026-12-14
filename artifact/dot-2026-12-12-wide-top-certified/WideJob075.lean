import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob075 : (((((((((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).drop 1).step).drop 16).drop 8).drop 4).drop 2).drop 1).good :=
  (d (b 1 (d (b 2 l (b 1 (d (b 7 (b 3 l l) (b 4 l l))) (d (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l)))))))) (d (b 2 (b 1 (d (b 38 (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 (b 2 l l) l))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))) l) (b 1 (d (b 52 (b 26 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 l l) (b 6 l l))) (b 26 (b 13 (b 6 l (b 3 l l)) (b 6 l (b 3 l l))) (b 13 (b 6 l l) (b 7 (b 3 l l) (b 3 l (b 2 l l))))))) (d l))))))

end LangtonsAnt.RankPorts.WideSight

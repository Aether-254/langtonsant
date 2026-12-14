import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob096 : (((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).drop 19).drop 10).drop 5).drop 2).drop 1).drop 1).step).take 2).good :=
  (b 1 (d (b 73 (b 36 (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 9 (b 4 l (b 2 l l)) (b 4 l (b 2 l l)))) (b 18 (b 9 (b 4 l (b 2 l l)) (b 4 l l)) (b 9 (b 4 l l) (b 5 l l)))) (b 36 (b 18 (b 9 (b 4 l (b 2 l (b 1 (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))) l))) (b 4 l l)) (b 9 (b 4 l l) (b 4 l (b 2 l l)))) (b 18 (b 9 (b 4 l l) (b 4 l (b 2 l l))) (b 9 (b 4 l l) (b 5 l (b 2 l l))))))) (d (b 22 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 l (b 3 l l))) (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 l l)))))

end LangtonsAnt.RankPorts.WideSight

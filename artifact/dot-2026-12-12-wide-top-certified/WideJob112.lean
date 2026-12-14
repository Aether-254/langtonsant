import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob112 : (((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).drop 1).step).drop 9).drop 4).drop 2).take 1).step).drop 31).drop 15).good :=
  (b 8 (b 4 (b 2 l (b 1 (d (b 2 (b 1 (d (b 4 l l)) l) (b 1 (d (b 6 (b 3 l l) (b 3 l l))) (d (b 26 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 l (b 3 l l)) (b 6 (b 3 l l) l))))))) l)) l) (b 4 l (b 2 l (b 1 l (d (b 3 (b 1 l (b 1 l (d (b 46 (b 23 (b 11 (b 5 l (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 11 (b 5 l (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 23 (b 11 (b 5 l (b 3 l l)) (b 6 (b 3 l l) l)) (b 11 (b 5 l (b 3 l l)) (b 6 l l))))))) (b 1 (d (b 4 l l)) (b 1 (d (b 41 (b 20 (b 10 (b 5 l (b 2 l l)) (b 5 (b 2 l l) l)) (b 10 (b 5 l l) (b 5 l (b 3 l l)))) (b 20 (b 10 (b 5 (b 2 l l) l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))) (d (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))))))))))

end LangtonsAnt.RankPorts.WideSight

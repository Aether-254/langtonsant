import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob090 : ((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).drop 2).take 1).step).drop 39).take 19).good :=
  (b 9 (b 4 (b 2 l (b 1 l (d (b 7 (b 3 l l) (b 4 l l))))) (b 2 l (b 1 (d l) (b 1 (d (b 5 l l)) (d (b 9 (b 4 l l) (b 4 l l))))))) (b 5 (b 2 (b 1 l l) (b 1 (d (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 l (b 3 l l))) (b 14 (b 7 (b 3 l l) l) (b 7 l l)))) (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) l))) (d (b 4 l l))))) (b 2 (b 1 (d (b 32 (b 16 (b 8 (b 4 (b 2 l (b 1 (d l) l)) l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 (b 2 l (b 1 (d (b 6 (b 3 l l) l)) l)) (b 2 l l)) (b 4 (b 2 l (b 1 (d (b 2 (b 1 l (d (b 4 l l))) l)) l)) l))))) (d (b 4 l l))) (b 1 (d (b 8 (b 4 l l) l)) l))))

end LangtonsAnt.RankPorts.WideSight

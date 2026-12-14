import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob032 : (((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).take 109).good :=
  (b 54 (b 27 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l (b 2 l (b 1 l (d (b 3 l l)))))))) (b 27 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 (b 1 l (b 1 l (d (b 7 (b 3 l l) (b 4 l l))))) l) (b 3 l (b 2 l (b 1 (d (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))) l)))))))

end LangtonsAnt.RankPorts.WideSight

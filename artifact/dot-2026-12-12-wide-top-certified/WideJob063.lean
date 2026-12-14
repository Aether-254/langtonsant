import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob063 : (((((((((((((((((((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).take 2).good :=
  (b 1 (d (b 164 (b 82 (b 41 (b 20 (b 10 (b 5 l l) (b 5 (b 2 l l) l)) (b 10 (b 5 l l) (b 5 l (b 3 l l)))) (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l (b 3 l l))))) (b 41 (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))) (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l (b 3 l l)))))) (b 82 (b 41 (b 20 (b 10 (b 5 (b 2 l l) l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l (b 3 l l)))) (b 20 (b 10 (b 5 (b 2 l l) l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l)))) (b 41 (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))) (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))))) l)

end LangtonsAnt.RankPorts.WideSight

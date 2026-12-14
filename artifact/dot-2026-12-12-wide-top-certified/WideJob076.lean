import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob076 : (((((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).take 6).good :=
  (b 3 l (b 1 l (b 1 (d (b 33 (b 16 (b 8 (b 4 l (b 2 l l)) (b 4 l (b 2 l l))) (b 8 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))) l)))

end LangtonsAnt.RankPorts.WideSight

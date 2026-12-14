import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob057 : (((((((((((((((((((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).take 2).take 1).step).drop 36).drop 18).take 9).drop 4).drop 2).drop 1).drop 1).step).drop 12).take 6).drop 3).drop 1).drop 1).step).take 5).good :=
  (b 2 (b 1 (d (b 10 (b 5 l l) (b 5 l (b 3 l l)))) (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l))))) (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 1 (d (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 7 (b 3 l l) (b 4 l l)))) l)))

end LangtonsAnt.RankPorts.WideSight

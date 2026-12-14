import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob001 : (((r0).drop 1).take 1).good :=
  (d (b 2 (b 1 (d (b 5 (b 2 (b 1 l (d (b 12 (b 6 l l) (b 6 l l)))) (b 1 l (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l))) (b 2 (b 1 (d (b 12 (b 6 l l) (b 6 l l))) l) (b 1 (d (b 12 (b 6 l l) (b 6 l l))) (b 1 (d (b 2 l (b 1 l (d (b 8 (b 4 l l) l))))) (d (b 2 (b 1 (d (b 32 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 l l)) (b 16 (b 8 l l) (b 8 l l)))) (d (b 29 (b 14 (b 7 l l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l))))) (b 1 (d (b 4 l l)) (d (b 10 (b 5 l l) (b 5 l l))))))))))) l) (b 1 (d (b 1 (d (b 12 (b 6 l l) (b 6 l l))) (d (b 12 (b 6 l l) l)))) l)))

end LangtonsAnt.RankPorts.WideSight

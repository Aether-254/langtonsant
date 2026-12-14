import WideRoots

namespace LangtonsAnt.RankPorts.WideSight
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem WideJob077 : ((((((((((((((((((((((((((((((r2).drop 1).step).take 2).take 1).step).drop 5).drop 2).drop 1).drop 1).step).take 2).take 1).step).drop 109).drop 55).drop 27).take 14).take 7).drop 3).take 2).take 1).step).drop 7).drop 4).drop 2).take 1).step).drop 6).take 3).good :=
  (b 1 (d (b 45 (b 22 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 5 (b 2 l l) (b 3 l l))) (b 11 (b 5 l l) (b 6 l (b 3 l l)))) (b 23 (b 11 (b 5 (b 2 l l) (b 3 l l)) (b 6 (b 3 l l) l)) (b 11 (b 5 l (b 3 (b 1 l (b 1 l l)) l)) (b 6 (b 3 l (b 1 l (b 1 (d l) l))) (b 3 (b 1 l (b 1 (d (d (b 4 l l))) l)) (b 1 l (b 1 (d (b 3 (b 1 (d (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 1 (d (b 7 (b 3 l l) (b 4 l l))) (d (b 4 l l)))) (b 1 (d (b 4 l l)) (b 1 (d (b 7 (b 3 l l) (b 4 l l))) l)))) l)))))))) (b 1 (d (b 2 l (b 1 l (d (b 4 l l))))) (d (b 41 (b 20 (b 10 (b 5 (b 2 l l) l) (b 5 (b 2 l l) (b 2 l l))) (b 10 (b 5 l l) (b 5 l (b 3 l l)))) (b 21 (b 10 (b 5 l l) (b 5 l (b 3 l l))) (b 10 (b 5 l l) (b 5 l l)))))))

end LangtonsAnt.RankPorts.WideSight

import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob034 : ((((((((topWork).drop 1).drop 1).step).take 2).take 1).step).drop 4).good :=
  (b 2 (b 1 (d (b 57 (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l)))) (b 28 (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))) (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l)))))) l) (b 1 (d (b 38 (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 9 (b 4 l (b 2 (b 1 (d (b 5 l l)) l) l)) (b 5 l (b 2 (b 1 l (d (b 4 l l))) (b 1 l (b 1 l l)))))))) l))

end LangtonsAnt.RankPorts.Triad

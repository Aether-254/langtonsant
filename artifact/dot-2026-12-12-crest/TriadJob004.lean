import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob004 : (((((((topWork).take 1).step).take 32).take 16).drop 8).drop 4).good :=
  (b 2 (b 1 (d (b 8 (b 4 l l) (b 4 l l))) (d (b 53 (b 26 (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l)))) (b 27 (b 13 (b 6 (b 3 l l) l) (b 7 l (b 3 l l))) (b 13 (b 6 l l) (b 7 l l)))))) (b 1 (d (b 31 (b 15 (b 7 (b 3 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 15 (b 7 (b 3 l l) (b 4 (b 2 l (b 1 l l)) l)) (b 8 (b 4 l l) (b 4 l (b 2 l (b 1 l (d (b 4 l l))))))))) l))

end LangtonsAnt.RankPorts.Triad

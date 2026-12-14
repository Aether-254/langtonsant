import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob035 : ((((((((topWork).drop 1).drop 1).step).take 2).drop 1).step).take 2).good :=
  (b 1 (d (b 64 (b 32 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 (b 2 l (b 1 l (d l))) l)) (b 8 (b 4 l l) (b 4 l l)))) (b 32 (b 16 (b 8 (b 4 l l) (b 4 (b 2 l (b 1 l l)) l)) (b 8 l l)) (b 16 (b 8 (b 4 l (b 2 l (b 1 l (d (b 3 l l))))) l) (b 8 (b 4 l l) l))))) (d (b 10 (b 5 (b 2 (b 1 l l) l) (b 2 (b 1 (d (b 9 (b 4 l l) (b 4 l l))) l) (b 1 (d (b 7 (b 3 l l) (b 3 l l))) l))) l)))

end LangtonsAnt.RankPorts.Triad

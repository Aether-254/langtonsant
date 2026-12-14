import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob000 : (((((((topWork).take 1).step).take 32).take 16).take 8).take 4).good :=
  (b 2 (b 1 l (d (b 8 (b 4 l l) (b 4 l l)))) (b 1 (d (b 8 (b 4 l l) (b 4 l l))) (d (b 94 (b 47 (b 23 (b 11 (b 5 l l) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 23 (b 11 (b 5 l (b 3 l l)) (b 6 l l)) (b 12 (b 6 l (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))) (b 47 (b 23 (b 11 (b 5 l (b 3 l l)) (b 6 (b 3 l l) l)) (b 12 (b 6 (b 3 l l) l) (b 6 l l))) (b 23 (b 11 (b 5 l l) (b 6 l l)) (b 12 (b 6 l l) (b 6 l l))))))))

end LangtonsAnt.RankPorts.Triad

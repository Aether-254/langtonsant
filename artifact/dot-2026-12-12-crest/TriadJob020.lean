import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob020 : (((((((topWork).drop 1).take 1).step).take 8).drop 4).drop 2).good :=
  (b 1 l (d (b 3 (b 1 (d (b 4 l l)) (b 1 (d (b 18 (b 9 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))) (d (b 10 (b 5 l l) (b 5 l l))))) (b 1 (d (b 44 (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l))) (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l l))))) (b 1 (d (b 6 l l)) (d (b 5 l l)))))))

end LangtonsAnt.RankPorts.Triad

import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob021 : (((((((topWork).drop 1).take 1).step).drop 8).take 4).take 2).good :=
  (b 1 l (d (b 8 (b 4 (b 2 (b 1 l (d (b 12 (b 6 (b 3 l l) l) (b 6 l l)))) l) (b 2 (b 1 l (d (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))) (b 1 l (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 l l)))))) (b 4 l (b 2 l (b 1 l (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))))))))

end LangtonsAnt.RankPorts.Triad

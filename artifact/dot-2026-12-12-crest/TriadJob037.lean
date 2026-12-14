import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob037 : (((((((((((((topWork).drop 1).drop 1).step).take 2).drop 1).step).drop 2).take 1).step).take 48).drop 24).take 12).good :=
  (b 6 (b 3 l (b 1 l (b 1 l (d (b 6 (b 3 l l) (b 3 l l)))))) (b 3 l (b 1 (d (b 9 (b 4 l (b 2 l l)) (b 4 l l))) (b 1 l (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) l)))))))

end LangtonsAnt.RankPorts.Triad

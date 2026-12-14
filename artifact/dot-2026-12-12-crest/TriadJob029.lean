import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob029 : ((((((((((((((topWork).drop 1).take 1).step).drop 8).drop 4).drop 2).drop 1).step).drop 2).take 1).step).drop 8).take 4).good :=
  (b 2 (b 1 (d (b 33 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) (b 4 l l))))) (d (b 70 (b 35 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l)))) (b 35 (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))) (b 17 (b 8 (b 4 l l) (b 4 l l)) (b 9 (b 4 l l) (b 4 l l))))))) (b 1 (d (b 6 l l)) (d (b 14 (b 7 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 4 l l))))))

end LangtonsAnt.RankPorts.Triad

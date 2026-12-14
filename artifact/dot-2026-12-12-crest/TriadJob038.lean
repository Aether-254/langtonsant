import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob038 : ((((((((((((((topWork).drop 1).drop 1).step).take 2).drop 1).step).drop 2).take 1).step).take 48).drop 24).drop 12).take 6).good :=
  (b 3 (b 1 l (b 1 (d (b 96 (b 48 (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l)))) (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))) (b 48 (b 24 (b 12 (b 6 (b 3 l l) (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 (b 3 l l) l) (b 6 l l))) (b 24 (b 12 (b 6 (b 3 l l) l) (b 6 (b 3 l l) (b 3 l l))) (b 12 (b 6 l (b 3 l l)) (b 6 (b 3 l l) (b 3 l l))))))) (d (b 4 l l)))) l)

end LangtonsAnt.RankPorts.Triad

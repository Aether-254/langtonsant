import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob030 : ((((((((((((((topWork).drop 1).take 1).step).drop 8).drop 4).drop 2).drop 1).step).drop 2).take 1).step).drop 8).drop 4).good :=
  (b 2 (b 1 l (d (b 20 (b 10 (b 5 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l l))))) l)

end LangtonsAnt.RankPorts.Triad

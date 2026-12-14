import TriadWork

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem TriadJob039 : ((((((((((((((topWork).drop 1).drop 1).step).take 2).drop 1).step).drop 2).take 1).step).take 48).drop 24).drop 12).drop 6).good :=
  (b 3 l (b 1 (d (b 23 (b 11 (b 5 l l) (b 6 l (b 3 l l))) (b 11 (b 5 l l) (b 6 l l)))) l))

end LangtonsAnt.RankPorts.Triad

import VaultFloor

namespace LangtonsAnt.RankPorts.Vault.Floor
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem FloorJob007 : ((((((((floorWork).drop 1).drop 1).step).take 2).drop 1).step).take 2).good :=
  (b 1 (d (b 27 (b 13 (b 6 l l) (b 7 l l)) (b 13 (b 6 l l) (b 7 l l)))) (d l))

end LangtonsAnt.RankPorts.Vault.Floor

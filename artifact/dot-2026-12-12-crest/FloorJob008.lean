import VaultFloor

namespace LangtonsAnt.RankPorts.Vault.Floor
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem FloorJob008 : (((((((((floorWork).drop 1).drop 1).step).take 2).drop 1).step).drop 2).take 1).good :=
  (d (b 44 (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 l (b 3 l (b 1 l (b 1 l (d (b 7 l l)))))))) (b 22 (b 11 (b 5 l l) (b 5 l l)) (b 11 (b 5 l l) (b 5 (b 2 l (b 1 (d (b 5 l l)) l)) (b 3 (b 1 l (b 1 (d (b 13 (b 6 l l) (b 7 l (b 3 l (b 2 (b 1 l l) l))))) l)) l))))))

end LangtonsAnt.RankPorts.Vault.Floor

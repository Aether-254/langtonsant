import Crest138Width16Roots

namespace LangtonsAnt.RankPorts.Vault.Short138
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Crest138Width16Job018 : (((((((((((((u138W16_0).drop 1).drop 1).step).take 2).drop 1).step).drop 2).take 1).step).take 44).drop 22).take 11).good :=
  (b 5 (b 2 l l) (b 3 (b 1 (d l) l) l))

end LangtonsAnt.RankPorts.Vault.Short138

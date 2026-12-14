import Crest138Width16Roots

namespace LangtonsAnt.RankPorts.Vault.Short138
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem Crest138Width16Job004 : (((((u138W16_0).take 1).step).drop 32).drop 16).good :=
  (b 8 (b 4 l (b 2 l l)) (b 4 (b 2 l (b 1 l (d (b 6 l l)))) (b 2 (b 1 l (d (b 6 (b 3 l l) l))) (b 1 (d (b 6 l l)) (d (b 13 (b 6 (b 3 l l) (b 3 l l)) (b 7 (b 3 l l) (b 3 l l))))))))

end LangtonsAnt.RankPorts.Vault.Short138

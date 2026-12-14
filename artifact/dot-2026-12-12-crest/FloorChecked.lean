import FloorJob000
import FloorJob001
import FloorJob002
import FloorJob003
import FloorJob004
import FloorJob005
import FloorJob006
import FloorJob007
import FloorJob008
import FloorJob009
import FloorJob010

namespace LangtonsAnt.RankPorts.Vault.Floor
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem floor_checked : floorWork.good :=
  (b 1 (d (b 32 (b 16 FloorJob000 FloorJob001) FloorJob002)) (b 1 (d (b 8 (b 4 FloorJob003 FloorJob004) FloorJob005)) (d (b 2 (b 1 FloorJob006 (d (b 2 FloorJob007 (b 1 FloorJob008 FloorJob009)))) FloorJob010))))

end LangtonsAnt.RankPorts.Vault.Floor

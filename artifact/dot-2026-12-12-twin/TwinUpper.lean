import TwinJob000
import TwinJob001
import TwinJob002
import TwinJob003
import TwinJob004
import TwinJob005

namespace LangtonsAnt.RankPorts.TwinWall
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem upper_checked : upperWork.good :=
  (b 1 TwinJob000 (d (b 2 (b 1 (d (b 5 TwinJob001 (b 2 TwinJob002 TwinJob003))) TwinJob004) TwinJob005)))

end LangtonsAnt.RankPorts.TwinWall

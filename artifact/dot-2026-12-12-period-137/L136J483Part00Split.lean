import L136J483Single00
import L136J483Single01
import L136J483Single02
import L136J483Single03
import L136J483Single04
import CacheLayer136d7

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
set_option quotPrecheck false

local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem L136J483Part00_good : (((((((cache_1_1_1_1_23_5_0).take 93).take 46).take 23)).take 11).take 5).good := (Work.join 1 L136J483Single00_good (Work.join 1 L136J483Single01_good (Work.join 1 L136J483Single02_good (Work.join 1 L136J483Single03_good L136J483Single04_good))))

end LangtonsAnt.RankPorts.ChartWork

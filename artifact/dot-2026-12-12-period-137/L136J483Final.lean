import L136J483Part00Split
import L136J483Part01
import L136J483Part02
import L136J483Part03
import L136J483Part04
import L136J483Part05
import L136J483Part06
import L136J483Part07
import L136J483Part08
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

private theorem leaf483 : ((((cache_1_1_1_1_23_5_0).take 93).take 46).take 23).good := (Work.join 11 (Work.join 5 L136J483Part00_good (Work.join 3 L136J483Part01_good L136J483Part02_good)) (Work.join 6 (Work.join 3 (Work.join 1 L136J483Part03_good (Work.join 1 L136J483Part04_good L136J483Part05_good)) L136J483Part06_good) (Work.join 3 L136J483Part07_good L136J483Part08_good)))

theorem Exact136SmallJob483 : ((((((((((((((((((((((((p136_1).drop 1).step).take 2).drop 1).step).drop 1).step).drop 12).drop 6).drop 3).drop 1).drop 1).step).drop 3).drop 1).drop 1).step).take 2).take 1).step).take 93).take 46).take 23).good := by
  rw [cache_1_1_correct]
  rw [cache_1_1_1_correct]
  rw [cache_1_1_1_1_correct]
  rw [cache_1_1_1_1_23_correct]
  rw [cache_1_1_1_1_23_5_correct]
  rw [cache_1_1_1_1_23_5_0_correct]
  exact leaf483

end LangtonsAnt.RankPorts.ChartWork

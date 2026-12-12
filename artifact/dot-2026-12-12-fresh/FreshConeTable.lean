import FreshConeBlock0
import FreshConeBlock1
import FreshConeBlock2
import FreshConeBlock3
import FreshConeBlock4
import FreshConeBlock5
import FreshConeBlock6
import FreshConeBlock7

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_13_0 : block test4_4 13 0 = true :=
  merge check4_4_12_0 check4_4_12_4096
private theorem check4_4_13_8192 : block test4_4 13 8192 = true :=
  merge check4_4_12_8192 check4_4_12_12288
private theorem check4_4_13_16384 : block test4_4 13 16384 = true :=
  merge check4_4_12_16384 check4_4_12_20480
private theorem check4_4_13_24576 : block test4_4 13 24576 = true :=
  merge check4_4_12_24576 check4_4_12_28672
private theorem check4_4_14_0 : block test4_4 14 0 = true :=
  merge check4_4_13_0 check4_4_13_8192
private theorem check4_4_14_16384 : block test4_4 14 16384 = true :=
  merge check4_4_13_16384 check4_4_13_24576
private theorem check4_4_15_0 : block test4_4 15 0 = true :=
  merge check4_4_14_0 check4_4_14_16384

theorem safe4_4 : Safe 4 false 15 credit4 32 :=
  safe_of_block (bits := 15) (table := table4) (by decide +kernel) check4_4_15_0
#print axioms safe4_4

end LangtonsAnt.DiagonalStrip.Fresh.Cone

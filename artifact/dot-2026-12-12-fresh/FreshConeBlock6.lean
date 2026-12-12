import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_24576 : block test4_4 9 24576 = true :=
  by decide +kernel
private theorem check4_4_9_25088 : block test4_4 9 25088 = true :=
  by decide +kernel
private theorem check4_4_9_25600 : block test4_4 9 25600 = true :=
  by decide +kernel
private theorem check4_4_9_26112 : block test4_4 9 26112 = true :=
  by decide +kernel
private theorem check4_4_9_26624 : block test4_4 9 26624 = true :=
  by decide +kernel
private theorem check4_4_9_27136 : block test4_4 9 27136 = true :=
  by decide +kernel
private theorem check4_4_9_27648 : block test4_4 9 27648 = true :=
  by decide +kernel
private theorem check4_4_9_28160 : block test4_4 9 28160 = true :=
  by decide +kernel
private theorem check4_4_10_24576 : block test4_4 10 24576 = true :=
  merge check4_4_9_24576 check4_4_9_25088
private theorem check4_4_10_25600 : block test4_4 10 25600 = true :=
  merge check4_4_9_25600 check4_4_9_26112
private theorem check4_4_10_26624 : block test4_4 10 26624 = true :=
  merge check4_4_9_26624 check4_4_9_27136
private theorem check4_4_10_27648 : block test4_4 10 27648 = true :=
  merge check4_4_9_27648 check4_4_9_28160
private theorem check4_4_11_24576 : block test4_4 11 24576 = true :=
  merge check4_4_10_24576 check4_4_10_25600
private theorem check4_4_11_26624 : block test4_4 11 26624 = true :=
  merge check4_4_10_26624 check4_4_10_27648
theorem check4_4_12_24576 : block test4_4 12 24576 = true :=
  merge check4_4_11_24576 check4_4_11_26624

end LangtonsAnt.DiagonalStrip.Fresh.Cone

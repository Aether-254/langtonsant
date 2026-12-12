import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_28672 : block test4_4 9 28672 = true :=
  by decide +kernel
private theorem check4_4_9_29184 : block test4_4 9 29184 = true :=
  by decide +kernel
private theorem check4_4_9_29696 : block test4_4 9 29696 = true :=
  by decide +kernel
private theorem check4_4_9_30208 : block test4_4 9 30208 = true :=
  by decide +kernel
private theorem check4_4_9_30720 : block test4_4 9 30720 = true :=
  by decide +kernel
private theorem check4_4_9_31232 : block test4_4 9 31232 = true :=
  by decide +kernel
private theorem check4_4_9_31744 : block test4_4 9 31744 = true :=
  by decide +kernel
private theorem check4_4_9_32256 : block test4_4 9 32256 = true :=
  by decide +kernel
private theorem check4_4_10_28672 : block test4_4 10 28672 = true :=
  merge check4_4_9_28672 check4_4_9_29184
private theorem check4_4_10_29696 : block test4_4 10 29696 = true :=
  merge check4_4_9_29696 check4_4_9_30208
private theorem check4_4_10_30720 : block test4_4 10 30720 = true :=
  merge check4_4_9_30720 check4_4_9_31232
private theorem check4_4_10_31744 : block test4_4 10 31744 = true :=
  merge check4_4_9_31744 check4_4_9_32256
private theorem check4_4_11_28672 : block test4_4 11 28672 = true :=
  merge check4_4_10_28672 check4_4_10_29696
private theorem check4_4_11_30720 : block test4_4 11 30720 = true :=
  merge check4_4_10_30720 check4_4_10_31744
theorem check4_4_12_28672 : block test4_4 12 28672 = true :=
  merge check4_4_11_28672 check4_4_11_30720

end LangtonsAnt.DiagonalStrip.Fresh.Cone

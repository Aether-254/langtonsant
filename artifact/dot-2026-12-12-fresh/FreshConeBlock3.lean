import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_12288 : block test4_4 9 12288 = true :=
  by decide +kernel
private theorem check4_4_9_12800 : block test4_4 9 12800 = true :=
  by decide +kernel
private theorem check4_4_9_13312 : block test4_4 9 13312 = true :=
  by decide +kernel
private theorem check4_4_9_13824 : block test4_4 9 13824 = true :=
  by decide +kernel
private theorem check4_4_9_14336 : block test4_4 9 14336 = true :=
  by decide +kernel
private theorem check4_4_9_14848 : block test4_4 9 14848 = true :=
  by decide +kernel
private theorem check4_4_9_15360 : block test4_4 9 15360 = true :=
  by decide +kernel
private theorem check4_4_9_15872 : block test4_4 9 15872 = true :=
  by decide +kernel
private theorem check4_4_10_12288 : block test4_4 10 12288 = true :=
  merge check4_4_9_12288 check4_4_9_12800
private theorem check4_4_10_13312 : block test4_4 10 13312 = true :=
  merge check4_4_9_13312 check4_4_9_13824
private theorem check4_4_10_14336 : block test4_4 10 14336 = true :=
  merge check4_4_9_14336 check4_4_9_14848
private theorem check4_4_10_15360 : block test4_4 10 15360 = true :=
  merge check4_4_9_15360 check4_4_9_15872
private theorem check4_4_11_12288 : block test4_4 11 12288 = true :=
  merge check4_4_10_12288 check4_4_10_13312
private theorem check4_4_11_14336 : block test4_4 11 14336 = true :=
  merge check4_4_10_14336 check4_4_10_15360
theorem check4_4_12_12288 : block test4_4 12 12288 = true :=
  merge check4_4_11_12288 check4_4_11_14336

end LangtonsAnt.DiagonalStrip.Fresh.Cone

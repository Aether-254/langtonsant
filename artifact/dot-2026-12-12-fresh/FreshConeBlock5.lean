import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_20480 : block test4_4 9 20480 = true :=
  by decide +kernel
private theorem check4_4_9_20992 : block test4_4 9 20992 = true :=
  by decide +kernel
private theorem check4_4_9_21504 : block test4_4 9 21504 = true :=
  by decide +kernel
private theorem check4_4_9_22016 : block test4_4 9 22016 = true :=
  by decide +kernel
private theorem check4_4_9_22528 : block test4_4 9 22528 = true :=
  by decide +kernel
private theorem check4_4_9_23040 : block test4_4 9 23040 = true :=
  by decide +kernel
private theorem check4_4_9_23552 : block test4_4 9 23552 = true :=
  by decide +kernel
private theorem check4_4_9_24064 : block test4_4 9 24064 = true :=
  by decide +kernel
private theorem check4_4_10_20480 : block test4_4 10 20480 = true :=
  merge check4_4_9_20480 check4_4_9_20992
private theorem check4_4_10_21504 : block test4_4 10 21504 = true :=
  merge check4_4_9_21504 check4_4_9_22016
private theorem check4_4_10_22528 : block test4_4 10 22528 = true :=
  merge check4_4_9_22528 check4_4_9_23040
private theorem check4_4_10_23552 : block test4_4 10 23552 = true :=
  merge check4_4_9_23552 check4_4_9_24064
private theorem check4_4_11_20480 : block test4_4 11 20480 = true :=
  merge check4_4_10_20480 check4_4_10_21504
private theorem check4_4_11_22528 : block test4_4 11 22528 = true :=
  merge check4_4_10_22528 check4_4_10_23552
theorem check4_4_12_20480 : block test4_4 12 20480 = true :=
  merge check4_4_11_20480 check4_4_11_22528

end LangtonsAnt.DiagonalStrip.Fresh.Cone

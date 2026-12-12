import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_4096 : block test4_4 9 4096 = true :=
  by decide +kernel
private theorem check4_4_9_4608 : block test4_4 9 4608 = true :=
  by decide +kernel
private theorem check4_4_9_5120 : block test4_4 9 5120 = true :=
  by decide +kernel
private theorem check4_4_9_5632 : block test4_4 9 5632 = true :=
  by decide +kernel
private theorem check4_4_9_6144 : block test4_4 9 6144 = true :=
  by decide +kernel
private theorem check4_4_9_6656 : block test4_4 9 6656 = true :=
  by decide +kernel
private theorem check4_4_9_7168 : block test4_4 9 7168 = true :=
  by decide +kernel
private theorem check4_4_9_7680 : block test4_4 9 7680 = true :=
  by decide +kernel
private theorem check4_4_10_4096 : block test4_4 10 4096 = true :=
  merge check4_4_9_4096 check4_4_9_4608
private theorem check4_4_10_5120 : block test4_4 10 5120 = true :=
  merge check4_4_9_5120 check4_4_9_5632
private theorem check4_4_10_6144 : block test4_4 10 6144 = true :=
  merge check4_4_9_6144 check4_4_9_6656
private theorem check4_4_10_7168 : block test4_4 10 7168 = true :=
  merge check4_4_9_7168 check4_4_9_7680
private theorem check4_4_11_4096 : block test4_4 11 4096 = true :=
  merge check4_4_10_4096 check4_4_10_5120
private theorem check4_4_11_6144 : block test4_4 11 6144 = true :=
  merge check4_4_10_6144 check4_4_10_7168
theorem check4_4_12_4096 : block test4_4 12 4096 = true :=
  merge check4_4_11_4096 check4_4_11_6144

end LangtonsAnt.DiagonalStrip.Fresh.Cone

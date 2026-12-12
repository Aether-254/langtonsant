import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_0 : block test4_4 9 0 = true :=
  by decide +kernel
private theorem check4_4_9_512 : block test4_4 9 512 = true :=
  by decide +kernel
private theorem check4_4_9_1024 : block test4_4 9 1024 = true :=
  by decide +kernel
private theorem check4_4_9_1536 : block test4_4 9 1536 = true :=
  by decide +kernel
private theorem check4_4_9_2048 : block test4_4 9 2048 = true :=
  by decide +kernel
private theorem check4_4_9_2560 : block test4_4 9 2560 = true :=
  by decide +kernel
private theorem check4_4_9_3072 : block test4_4 9 3072 = true :=
  by decide +kernel
private theorem check4_4_9_3584 : block test4_4 9 3584 = true :=
  by decide +kernel
private theorem check4_4_10_0 : block test4_4 10 0 = true :=
  merge check4_4_9_0 check4_4_9_512
private theorem check4_4_10_1024 : block test4_4 10 1024 = true :=
  merge check4_4_9_1024 check4_4_9_1536
private theorem check4_4_10_2048 : block test4_4 10 2048 = true :=
  merge check4_4_9_2048 check4_4_9_2560
private theorem check4_4_10_3072 : block test4_4 10 3072 = true :=
  merge check4_4_9_3072 check4_4_9_3584
private theorem check4_4_11_0 : block test4_4 11 0 = true :=
  merge check4_4_10_0 check4_4_10_1024
private theorem check4_4_11_2048 : block test4_4 11 2048 = true :=
  merge check4_4_10_2048 check4_4_10_3072
theorem check4_4_12_0 : block test4_4 12 0 = true :=
  merge check4_4_11_0 check4_4_11_2048

end LangtonsAnt.DiagonalStrip.Fresh.Cone

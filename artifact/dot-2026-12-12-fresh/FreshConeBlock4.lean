import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_16384 : block test4_4 9 16384 = true :=
  by decide +kernel
private theorem check4_4_9_16896 : block test4_4 9 16896 = true :=
  by decide +kernel
private theorem check4_4_9_17408 : block test4_4 9 17408 = true :=
  by decide +kernel
private theorem check4_4_9_17920 : block test4_4 9 17920 = true :=
  by decide +kernel
private theorem check4_4_9_18432 : block test4_4 9 18432 = true :=
  by decide +kernel
private theorem check4_4_9_18944 : block test4_4 9 18944 = true :=
  by decide +kernel
private theorem check4_4_9_19456 : block test4_4 9 19456 = true :=
  by decide +kernel
private theorem check4_4_9_19968 : block test4_4 9 19968 = true :=
  by decide +kernel
private theorem check4_4_10_16384 : block test4_4 10 16384 = true :=
  merge check4_4_9_16384 check4_4_9_16896
private theorem check4_4_10_17408 : block test4_4 10 17408 = true :=
  merge check4_4_9_17408 check4_4_9_17920
private theorem check4_4_10_18432 : block test4_4 10 18432 = true :=
  merge check4_4_9_18432 check4_4_9_18944
private theorem check4_4_10_19456 : block test4_4 10 19456 = true :=
  merge check4_4_9_19456 check4_4_9_19968
private theorem check4_4_11_16384 : block test4_4 11 16384 = true :=
  merge check4_4_10_16384 check4_4_10_17408
private theorem check4_4_11_18432 : block test4_4 11 18432 = true :=
  merge check4_4_10_18432 check4_4_10_19456
theorem check4_4_12_16384 : block test4_4 12 16384 = true :=
  merge check4_4_11_16384 check4_4_11_18432

end LangtonsAnt.DiagonalStrip.Fresh.Cone

import FreshConeData

namespace LangtonsAnt.DiagonalStrip.Fresh.Cone
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem check4_4_9_8192 : block test4_4 9 8192 = true :=
  by decide +kernel
private theorem check4_4_9_8704 : block test4_4 9 8704 = true :=
  by decide +kernel
private theorem check4_4_9_9216 : block test4_4 9 9216 = true :=
  by decide +kernel
private theorem check4_4_9_9728 : block test4_4 9 9728 = true :=
  by decide +kernel
private theorem check4_4_9_10240 : block test4_4 9 10240 = true :=
  by decide +kernel
private theorem check4_4_9_10752 : block test4_4 9 10752 = true :=
  by decide +kernel
private theorem check4_4_9_11264 : block test4_4 9 11264 = true :=
  by decide +kernel
private theorem check4_4_9_11776 : block test4_4 9 11776 = true :=
  by decide +kernel
private theorem check4_4_10_8192 : block test4_4 10 8192 = true :=
  merge check4_4_9_8192 check4_4_9_8704
private theorem check4_4_10_9216 : block test4_4 10 9216 = true :=
  merge check4_4_9_9216 check4_4_9_9728
private theorem check4_4_10_10240 : block test4_4 10 10240 = true :=
  merge check4_4_9_10240 check4_4_9_10752
private theorem check4_4_10_11264 : block test4_4 10 11264 = true :=
  merge check4_4_9_11264 check4_4_9_11776
private theorem check4_4_11_8192 : block test4_4 11 8192 = true :=
  merge check4_4_10_8192 check4_4_10_9216
private theorem check4_4_11_10240 : block test4_4 11 10240 = true :=
  merge check4_4_10_10240 check4_4_10_11264
theorem check4_4_12_8192 : block test4_4 12 8192 = true :=
  merge check4_4_11_8192 check4_4_11_10240

end LangtonsAnt.DiagonalStrip.Fresh.Cone

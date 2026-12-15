import RippleFinish

namespace LangtonsAnt.Ripple.Hunt
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- The 19-bit common prefix is 0001010110010011011, earliest bit first. -/
theorem budget4 (N : Nat) : Enough 4 N ↔ 20≤N :=
  tight (n:=17) (r:=444840) (by decide +kernel) (by decide +kernel)

end LangtonsAnt.Ripple.Hunt

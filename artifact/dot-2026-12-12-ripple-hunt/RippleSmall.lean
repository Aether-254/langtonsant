import RippleFinish

namespace LangtonsAnt.Ripple.Hunt
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- The 2-bit common prefix is 00, earliest bit first. -/
theorem budget0 (N : Nat) : Enough 0 N ↔ 3≤N :=
  tight (n:=0) (r:=0) (by decide +kernel) (by decide +kernel)

/-- The 4-bit common prefix is 0001, earliest bit first. -/
theorem budget1 (N : Nat) : Enough 1 N ↔ 5≤N :=
  tight (n:=2) (r:=8) (by decide +kernel) (by decide +kernel)

/-- The 6-bit common prefix is 000011, earliest bit first. -/
theorem budget2 (N : Nat) : Enough 2 N ↔ 7≤N :=
  tight (n:=4) (r:=48) (by decide +kernel) (by decide +kernel)

/-- The 12-bit common prefix is 000000110001, earliest bit first. -/
theorem budget3 (N : Nat) : Enough 3 N ↔ 13≤N :=
  tight (n:=10) (r:=2240) (by decide +kernel) (by decide +kernel)

end LangtonsAnt.Ripple.Hunt

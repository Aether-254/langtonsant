import AtollSound

/-! # The seven directed deficient cases excluded by the sparse cycle -/
namespace LangtonsAnt.OddTransit.Atoll

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem c021220 : check 0 2 true 2 2 false=true := by decide +kernel
theorem c111000 : check 1 1 true 0 0 false=true := by decide +kernel
theorem c120110 : check 1 2 false 1 1 false=true := by decide +kernel
theorem c120220 : check 1 2 false 2 2 false=true := by decide +kernel
theorem c211001 : check 2 1 true 0 0 true=true := by decide +kernel
theorem c220021 : check 2 2 false 0 2 true=true := by decide +kernel
theorem c220120 : check 2 2 false 1 2 false=true := by decide +kernel

end LangtonsAnt.OddTransit.Atoll

import RippleFold

namespace LangtonsAnt.Ripple.Hunt
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem after_north :
    hunt 22 (1,1) .north [((1,0),false),((0,0),true)] 4 4=false := by decide +kernel

end LangtonsAnt.Ripple.Hunt

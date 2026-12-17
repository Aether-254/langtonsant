import SignRigidBits

/-!
# The 22 local checks

The only numerical certification here uses the previously verified
literal seed word and the existing list of first-visit phases.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

set_option maxRecDepth 5000 in
set_option maxHeartbeats 450000 in
theorem checked : check=true := by decide +kernel

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

import CyanSchedule

/-!
# Joint quota ramp for exact-152 and duration-free contact bounds

Only the first cap is one unit above the 36-ramp. The ten-, eleven-
and twelve-cut quotas and the gate at eleven do not change.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Amber
open Packed

def quota (c : Cursor) : Nat × Nat :=
  if c.depth<9 then (9,37) else Cyan.liftCap 36 c

def ramp : Trial := ⟨⟨true,12,quota⟩,Cyan.horizon,Cyan.gate⟩

end LangtonsAnt.RankPorts.TwinWall.Amber

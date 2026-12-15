import SunsetSweep

/-! # Two upper quotas, one lower quota -/
namespace LangtonsAnt.RankPorts.TwinWall.Sunset

def upperSweep : Sweep :=
  ⟨true,10,fun c => if c.depth<9 then (9,35) else
    (10, if c.even+c.oddCost≤32 then 43 else 39)⟩

def lowerProbe : Probe := ⟨false,8,30⟩

end LangtonsAnt.RankPorts.TwinWall.Sunset

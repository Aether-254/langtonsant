import LightGraph

namespace LangtonsAnt.OddTransit.Light

/-- 260 nonempty ordered split traces, including both choices of
    which transit each labelled white must precede. -/
theorem checked : scan [] 4 = true := by
  decide +kernel

end LangtonsAnt.OddTransit.Light


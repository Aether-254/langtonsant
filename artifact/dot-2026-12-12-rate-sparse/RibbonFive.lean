import RibbonSeek

/-!
# The five admissible short-gap histories

Only the 26-step tests on these five existing traces are numerical.
No empirical word list or external computation is imported.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem quick_ok : audit quick=true := by decide +kernel
theorem ten_ok : audit uniqueTen=true := by decide +kernel
theorem common_ok : audit usualFourteen=true := by decide +kernel
theorem low_ok : audit low=true := by decide +kernel
theorem rival_ok : audit rival=true := by decide +kernel

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.quick_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.ten_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.common_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.low_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.rival_ok

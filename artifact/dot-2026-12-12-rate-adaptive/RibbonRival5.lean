import RibbonRival4

namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

set_option maxRecDepth 8192

theorem row10 : batch10.all ok=true := by decide +kernel
theorem row11 : batch11.all ok=true := by decide +kernel

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.row11

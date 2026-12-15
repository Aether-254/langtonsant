import RibbonMasks

namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

set_option maxRecDepth 8192

theorem row00 : batch00.all ok=true := by decide +kernel
theorem row01 : batch01.all ok=true := by decide +kernel

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.row01

import RibbonRival1

namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

set_option maxRecDepth 8192

theorem row04 : batch04.all ok=true := by decide +kernel
theorem row05 : batch05.all ok=true := by decide +kernel

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.row05

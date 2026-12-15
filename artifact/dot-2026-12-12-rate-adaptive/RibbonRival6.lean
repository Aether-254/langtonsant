import RibbonRival5

namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

set_option maxRecDepth 8192

theorem row12 : batch12.all ok=true := by decide +kernel
theorem row13 : batch13.all ok=true := by decide +kernel

theorem rivals : masks.all ok=true := by
  simp only [masks,List.all_append,row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,Bool.and_true]

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.rivals

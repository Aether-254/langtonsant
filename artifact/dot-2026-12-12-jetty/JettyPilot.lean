import JettyCheck

/-!
# Budget zero, one and two west-exit deadlines
-/
namespace LangtonsAnt.Pigment.Jetty
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

theorem small :
    check 2 141 .east 0 0 0=true ∧
    check 38 141 .east 0 0 1=true ∧
    check 106 141 .east 0 0 2=true := by
  decide +kernel

#print axioms small
end LangtonsAnt.Pigment.Jetty

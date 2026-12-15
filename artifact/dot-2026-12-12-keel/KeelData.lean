import KeelFrame

/-!
# Four marked sites suffice for a delayed protected launch
-/
namespace LangtonsAnt.Pigment.Keel
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def starter : FiniteState := ⟨[(0,-1),(1,1),(2,2),(1,3)],(0,0),.east⟩

theorem checked :
    before starter 207=true ∧ latch (starter.run 207)=true ∧
    (starter.run 207).pos=(7,2) ∧ (starter.run 207).dir=.north ∧
    (starter.run 1).pos=(0,-1) ∧ (starter.run 22).pos=(1,1) ∧
    (starter.run 32).pos=(2,2) ∧ (starter.run 58).pos=(1,3) := by
  decide +kernel

#print axioms checked
end LangtonsAnt.Pigment.Keel

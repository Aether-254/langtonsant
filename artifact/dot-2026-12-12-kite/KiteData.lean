import KiteFrame

/-!
# A three-site diagonal launch

The brief excursion to x=−1 at index 50 is allowed: it stays in
the fresh diagonal half-plane. This is not an axial half-plane launch.
-/
namespace LangtonsAnt.Pigment.Kite
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def starter : FiniteState := ⟨[(0,0),(1,0),(1,2)],(0,0),.east⟩

theorem checked :
    before starter 290=true ∧ latch (starter.run 290)=true ∧
    (starter.run 290).pos=(1,7) ∧ (starter.run 290).dir=.west ∧
    (starter.run 3).pos=(1,0) ∧ (starter.run 39).pos=(1,2) ∧
    (starter.run 50).pos=(-1,3) := by
  decide +kernel

#print axioms checked
end LangtonsAnt.Pigment.Kite

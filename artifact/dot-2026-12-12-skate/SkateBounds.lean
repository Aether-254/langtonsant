import SkateBalance

/-!
# Finite-train delays and the terminal unpaired gap

The same obstruction threshold and the same chart apply to all
steps of a train. No monotonicity of either coordinate is required.
-/
namespace LangtonsAnt.Pigment.Skate
open Inlet Tack Palette
set_option maxHeartbeats 830000
variable {f : FiniteState} {r : Direction} {o p : Point}
  {K c d t u w : Nat}

theorem nineteen (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    19*(Bight.level r p-Bight.level r o) ≤ 2*((u:Int)-t)+18 := by
  exact (uniform f).bound z (by omega)

theorem nineteen_steps (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) (n : Nat)
    (h : Bight.level r p=Bight.level r o+2*(n:Int)) :
    t+19*n≤u+9 := by
  have y := nineteen z b
  omega

theorem twenty_two (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ r t o u p w, (K:Int)<Bight.level r o →
      Train f.toState r t o u p w →
      22*(Bight.level r p-Bight.level r o) ≤ 2*((u:Int)-t)+4 := by
  obtain ⟨k,h⟩ := obstruction a
  exact ⟨k,fun _ _ _ _ _ _ b z => h.bound z b⟩


#print axioms nineteen
#print axioms nineteen_steps
#print axioms twenty_two
end LangtonsAnt.Pigment.Skate

import CleatExcess

/-!
# Conditional rate at all sufficiently high records

Failure of Direct f 2 rules out every charged endpoint above a
uniform threshold. The converse is not used or asserted.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem Covers.conditional (c : Covers cost) (e : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ r t o v, (K:Int)<Bight.level r o → Record f.toState t r o → t≤v →
      let y := Bight.level r (run f.toState v).pos-Bight.level r o
      13*y ≤ (v:Int)-t+(if y%2=0 then 6 else -6) := by
  obtain ⟨k,h⟩ := Sluice.failure e
  refine ⟨k+2*radius f+3,?_⟩
  intro r t o v b z l
  have a : High f t r o := ⟨z,by omega⟩
  have m : ∀ j p, Bight.level r o+2≤Bight.level r p → Record f.toState j r p →
      ¬Sill.Vacant f.toState j r p := by
    intro j p u x v
    have d := (h j r p (by omega) x).disabled
    exact d ((Sluice.open_iff x (by omega)).mpr (.inr v))
  exact c.without a l (count_zero a (.inl rfl) m) (count_zero a (.inr rfl) m)

#print axioms Covers.conditional
end LangtonsAnt.Pigment.Cleat

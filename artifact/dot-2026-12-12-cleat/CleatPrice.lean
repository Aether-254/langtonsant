import CleatDebit
import MastTick
import WakeRoster

/-!
# The five terminal costs

The clock removes all odd durations. The record roster leaves
only the indicated possibilities below 26.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem price (z : Span f r u v p q) (l : v<u+26) :
    (v=u+10 ∧ residual (v-u)=12) ∨ (v=u+18 ∧ residual (v-u)=6) ∨
    (v=u+20 ∧ residual (v-u)=6) ∨ (v=u+22 ∧ residual (v-u)=4) ∨
    (v=u+24 ∧ residual (v-u)=2) := by
  have y := Mast.parity z
  have x : v=u+10 ∨ v=u+18 ∨ v=u+20 ∨ v=u+22 ∨ v=u+24 := by
    rcases Wake.roster z with ⟨_,b,_⟩|⟨_,_,b,_⟩|⟨_,_,b,_⟩|⟨_,b⟩ <;> omega
  rcases x with h|h|h|h|h
  · exact .inl ⟨h,by rw [show v-u=10 by omega];rfl⟩
  · exact .inr (.inl ⟨h,by rw [show v-u=18 by omega];rfl⟩)
  · exact .inr (.inr (.inl ⟨h,by rw [show v-u=20 by omega];rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨h,by rw [show v-u=22 by omega];rfl⟩)))
  exact .inr (.inr (.inr (.inr ⟨h,by rw [show v-u=24 by omega];rfl⟩)))

theorem costs (z : Span f r u v p q) (l : v<u+26) :
    (v=u+10 ∧ residual (v-u)=12) ∨ (v≠u+10 ∧ residual (v-u)≤6) := by
  rcases price z l with h|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl h
  all_goals exact .inr ⟨by omega,by omega⟩

#print axioms price
#print axioms costs
end LangtonsAnt.Pigment.Cleat

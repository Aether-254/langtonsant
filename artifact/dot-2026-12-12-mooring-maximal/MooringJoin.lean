import MooringPremium

/-!
# First-gap recurrence for the canonical plan

When an arbitrary valid split ends its first gap at an
inactive column, its join to the canonical suffix is a merge.
An active endpoint instead retains the boundary.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def blend (k : Nat) : List Nat → List Nat
  | [] => [k]
  | m::ds => (m+k)::ds

theorem blend_one (ds : List Nat) : blend 1 ds=extend ds := by
  cases ds <;> rfl

theorem blend_step (k : Nat) (ds : List Nat) :
    extend (blend k ds)=blend (k+1) ds := by
  cases ds <;> rfl

theorem shift_clear (c : Clear s N U (U+(k+1:Nat))) :
    Clear s N (U+1) ((U+1)+k) := by
  intro t e b l h
  exact c t e b (by omega) (by omega)

theorem inactive (c : Clear s N U (U+(k+1:Nat))) (e : 0<k) :
    U+1∉occupied s N := by
  intro h
  obtain ⟨t,w,z,g⟩ := occupied_iff.mp h
  exact c t w z (by omega) (by omega)

theorem leading (c : Clear s N U (U+k)) (e : 0<k) (r : Nat) :
    plan (occupied s N) U (k+r) =
      let ds := plan (occupied s N) (U+k) r
      if U+k ∈ occupied s N then k::ds else blend k ds := by
  dsimp only
  induction k generalizing U with
  | zero => omega
  | succ k ih =>
    rw [show k+1+r=k+r+1 by omega,plan]
    by_cases y : k=0
    · subst k
      rw [Nat.zero_add,blend_one]
      rfl
    have h : 0<k := by omega
    rw [ite_eq_right (inactive c h),ih (shift_clear c) h,show U+1+k=U+(k+1:Nat) by omega]
    split
    · rfl
    exact blend_step _ _

#print axioms blend_one
#print axioms blend_step
#print axioms shift_clear
#print axioms inactive
#print axioms leading
end LangtonsAnt.Foreland.Mooring

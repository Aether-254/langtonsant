import MooringLedger

/-!
# Strict gain on joining two consecutive clean stretches

This is an arithmetic statement about the fee, not an
assertion that the ant can physically attain it. Removing a
single unnecessary cut raises the accounting by 1 to 80 units.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem convex_step (n : Nat) :
    fee (n+1)+fee (n+1) ≤ fee n + fee (n+2) := by
  obtain ⟨b,d,l,h,g⟩ := tangent n
  have t := l.support (n+2)
  rw [Nat.mul_succ] at g
  rw [Nat.mul_add,Nat.mul_two] at t
  omega

theorem rise (e : i≤j) : fee (i+1)+fee j ≤ fee i+fee (j+1) := by
  induction j with
  | zero => rw [show i=0 by omega,Nat.add_comm]; exact Nat.le_refl _
  | succ j ih =>
    by_cases c : i=j+1
    · rw [c,Nat.add_comm]; exact Nat.le_refl _
    have h := ih (by omega)
    have g := convex_step j
    change fee (i+1)+fee (j+1) ≤ fee i+fee (j+2)
    omega

theorem strict_join (e : 0<i) (f : 0<j) : fee i+fee j+1 ≤ fee (i+j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · subst j
      have h := rise (show 1≤i from e)
      have t := small
      change fee 2 + fee i ≤ fee 1 + fee (i+1) at h
      change fee i+fee 1+1 ≤ fee (i+1)
      omega
    have g := ih (by omega)
    have h := rise (show j≤i+j by omega)
    change fee i+fee (j+1)+1 ≤ fee (i+j+1)
    omega

theorem bounded_join (i j : Nat) : fee (i+j) ≤ fee i+fee j+80 := by
  obtain ⟨b,d,l,h,_⟩ := tangent (i+j)
  have m := l.support i
  have n := l.support j
  have p : d≤80 := by cases l <;> decide
  rw [Nat.mul_add] at h
  omega

theorem join_examples :
    fee (1+1)=fee 1+fee 1+1 ∧ fee (13+13)=fee 13+fee 13+80 := by decide

#print axioms convex_step
#print axioms rise
#print axioms strict_join
#print axioms bounded_join
#print axioms join_examples
end LangtonsAnt.Foreland.Mooring

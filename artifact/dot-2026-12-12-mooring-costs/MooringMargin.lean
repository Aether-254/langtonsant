import MooringPremium

/-!
# The incremental price beyond the first unit

When the number of stretches is fixed, one unit is reserved
for every stretch. Combining the remaining lengths of any
two nontrivial stretches raises the total by 1 to 70.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def margin (n : Nat) := fee (n+1)-1

theorem margin_eq (n : Nat) : margin n+1=fee (n+1) := by
  have e := Line.one.support (n+1)
  unfold margin
  omega

theorem margin_zero : margin 0=0 := by decide

theorem margin_rise (e : i≤j) :
    margin (i+1)+margin j ≤ margin i+margin (j+1) := by
  have p := rise (Nat.succ_le_succ e)
  have a := margin_eq (i+1)
  have b := margin_eq (j+1)
  have c := margin_eq i
  have d := margin_eq j
  change fee (i+1+1)+fee (j+1) ≤ fee (i+1)+fee (j+1+1) at p
  omega

theorem margin_strict (e : 0<i) (f : 0<j) :
    margin i+margin j+1 ≤ margin (i+j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · subst j
      have h := margin_rise (show 1≤i from e)
      have t : margin 1=2 ∧ margin (1+1)=5 := by decide
      change margin i+margin 1+1 ≤ margin (i+1)
      omega
    have g := ih (by omega)
    have h := margin_rise (show j≤i+j by omega)
    change margin i+margin (j+1)+1 ≤ margin (i+j+1)
    omega

theorem margin_ceiling (i j : Nat) :
    margin (i+j) ≤ margin i+margin j+70 := by
  obtain ⟨b,d,l,h,_⟩ := tangent (i+j+1)
  have a := l.support (i+1)
  have z := l.support (j+1)
  have t : d+1≤70+b := by cases l <;> decide
  rw [Nat.mul_succ] at a z
  rw [Nat.mul_succ,Nat.mul_add] at h
  have m := margin_eq (i+j)
  have n := margin_eq i
  have p := margin_eq j
  omega

theorem margin_endpoints :
    margin (1+1)=margin 1+margin 1+1 ∧
      margin (12+12)=margin 12+margin 12+70 := by decide

#print axioms margin_eq
#print axioms margin_zero
#print axioms margin_rise
#print axioms margin_strict
#print axioms margin_ceiling
#print axioms margin_endpoints
end LangtonsAnt.Foreland.Mooring

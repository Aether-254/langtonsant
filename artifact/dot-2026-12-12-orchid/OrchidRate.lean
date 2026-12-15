import OrchidCount

/-!
# A strict growth rate larger than 3/2 per read

The two states receive coefficients 60 and 61. Performing the
induction in pairs gives the rational base 106/47 > 9/4.
The arithmetic is entirely over natural numbers.
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 1000000

def score (d : Bool) : Nat := if d then 61 else 60

def Rate (d : Bool) (n : Nat) := score d*106^n≤80*47^n*count d n

theorem base (d : Bool) (n : Nat) (l : n<5) : Rate d n := by
  obtain ⟨a,b,c,e,f⟩ := small d
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 from by omega) with h|h|h|h|h <;>
    subst n <;> simp only [Rate,a,b,c,e,f] <;> cases d <;> decide

theorem lift {d : Bool} {n : Nat} (h : Rate d n) (j : Nat) :
    score d*47^j*106^n≤80*47^(n+j)*count d n := by
  unfold Rate at h
  rw [Nat.pow_add]
  have e := Nat.mul_le_mul_left (47^j) h
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 47^j*(score d*106^n)))
  exact Nat.le_trans e (Nat.le_of_eq (by ac_rfl))

theorem joined (d : Bool) (n : Nat)
    (a : Rate true (n+4)) (b : Rate false (n+4))
    (c : Rate true (n+2)) (e : Rate true n) : Rate d (n+5) := by
  have A := lift a 1
  have B := lift b 1
  have C := lift c 3
  have E := lift e 5
  rw [Nat.pow_add,Nat.mul_comm (106^n),←Nat.mul_assoc] at A B C
  change 361952144432*106^n≤80*47^(n+5)*count true (n+4) at A
  change 356018502720*106^n≤80*47^(n+5)*count false (n+4) at B
  change 71159868908*106^n≤80*47^(n+5)*count true (n+2) at C
  change 13990045427*106^n≤80*47^(n+5)*count true n at E
  unfold Rate
  rw [Nat.pow_add,Nat.mul_comm (106^n),←Nat.mul_assoc,recurrence]
  cases d
  · rw [show score false*106^5=802935346560 by rfl]
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mul_add]
    omega
  rw [show score true*106^5=816317602336 by rfl]
  simp only [ite_true,Nat.mul_add]
  omega

theorem rate (d : Bool) (n : Nat) : Rate d n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    by_cases a : n<5
    · exact base d n a
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [Nat.add_comm]
    exact joined _ m (ih _ (by omega) _) (ih _ (by omega) _)
      (ih _ (by omega) _) (ih _ (by omega) _)

#print axioms base
#print axioms lift
#print axioms joined
#print axioms rate
end LangtonsAnt.Pigment.Orchid

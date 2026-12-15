import LedgerRise

/-!
# A finite horizon for active ink

For period P and drift length L let J be the nearest integer to
P/(2L), with ties rounded up. A first visit at index k that fails
to remain a first visit at k+P must have k < J(P−L). The arithmetic
also permits other upper estimates for J when the two bounds hold.
-/
namespace LangtonsAnt.Pigment.Ledger
set_option maxHeartbeats 0
variable {P L J q r : Nat}

def layers (P L : Nat) := (P+L)/(2*L)
def cutoff (P L : Nat) := layers P L*(P-L)

structure Scale (P L J : Nat) : Prop where
  room : J*L≤P
  stop : P<J*L+J*L+L

theorem exact_scale (a : 0<L) (b : L≤P) : Scale P L (layers P L) := by
  have x := Nat.div_add_mod (P+L) (2*L)
  have y := Nat.mod_lt (P+L) (by omega : 0<2*L)
  change 2*L*layers P L + (P+L)%(2*L)=P+L at x
  rw [Nat.mul_comm (2*L),Nat.mul_comm 2,←Nat.mul_assoc,Nat.mul_two] at x
  rw [Nat.mul_comm 2] at y
  constructor <;> omega

theorem Scale.bound (a : Scale P L J) (r0 : r<P)
    (cases : (q*L+q*L+L≤P ∧ r+q*L+L<P) ∨ q*L+q*L+3*L≤P) :
    r+q*P < J*(P-L) := by
  have x := a.room
  have y := a.stop
  rw [Nat.mul_sub]
  by_cases e : q+1<J
  · have w := Nat.mul_le_mul_right P (show q+1+1≤J by omega)
    rw [Nat.succ_mul,Nat.succ_mul] at w
    omega
  have w := Nat.mul_le_mul_right L (show J≤q+1 by omega)
  rw [Nat.succ_mul] at w
  have k : q+1=J := by
    by_cases g : J≤q
    · have v := Nat.mul_le_mul_right L g
      omega
    omega
  subst J
  rw [Nat.succ_mul,Nat.succ_mul]
  rw [Nat.succ_mul] at y
  omega

theorem cutoff_le (P L : Nat) (a : 0<L) : cutoff P L≤P*P := by
  by_cases b : L≤P
  · have m := (exact_scale a b).room
    have r := Nat.mul_le_mul_left (layers P L) (show 1≤L by omega)
    rw [Nat.mul_one] at r
    exact Nat.mul_le_mul (by omega : layers P L≤P) (Nat.sub_le _ _)
  simp [cutoff,Nat.sub_eq_zero_of_le (by omega : P≤L)]

#print axioms exact_scale
#print axioms Scale.bound
#print axioms cutoff_le
end LangtonsAnt.Pigment.Ledger

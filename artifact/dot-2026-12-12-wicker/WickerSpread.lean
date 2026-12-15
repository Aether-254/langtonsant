import WickerExchange

/-!
# Six copies keep every address visible and prevent a whole-address swap

For n payload bits, one row contains 6n eight-bit units. The two caps
add 32 letters. A selected interval is longer than 48n+15 but no
longer than 96n+30. Corresponding unit starts on the two outer rows
are always 96n+32 apart.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 1300000
variable {n l w i j : Nat}

def height (n : Nat) := 48*n+15
def again (n : Nat) (xs : List Bool) : Feed := fun t => bit xs (t%n)
def payload (n : Nat) (xs : List Bool) := diagonal (6*n) (again n xs)

def Hit (n l w i : Nat) :=
  region l w (startA i)=true ∨ region l w (startB (6*n) i)=true ∨
    region l w (startC (6*n) i)=true

theorem length (n : Nat) (xs : List Bool) : (payload n xs).length=144*n+32 := by
  rw [payload,diag_len]
  omega

theorem in_region : region l w i=true ↔ l≤i ∧ i<l+w :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem visible (a : j<n) (b : height n<w) (c : l+w≤144*n+32) :
    Hit n l w (j+n) ∨ Hit n l w (j+4*n) := by
  unfold height at b
  simp only [Hit,in_region,startA,startB,startC]
  omega

theorem address (a : j<n) (b : height n<w) (c : l+w≤144*n+32) :
    ∃ i<6*n, i%n=j ∧ Hit n l w i := by
  rcases visible a b c with u|u
  · exact ⟨j+n,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt a],u⟩
  exact ⟨j+4*n,by omega,by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt a],u⟩

theorem too_far (s : w≤2*height n) (p : region l w (startA i)=true)
    (q : region l w (startC (6*n) i)=true) : False := by
  unfold height at s
  simp only [in_region,startA,startC] at p q
  omega

theorem divided (s : w≤2*height n) (p : Hit n l w i)
    (a : region l w (startA i)=region l w (startB (6*n) i))
    (b : region l w (startB (6*n) i)=region l w (startC (6*n) i)) : False := by
  unfold Hit at p
  rw [a,b] at p
  have e : region l w (startC (6*n) i)=true := by simpa using p
  exact too_far (i:=i) s (a.trans (b.trans e)) e

#print axioms length
#print axioms visible
#print axioms address
#print axioms too_far
#print axioms divided
end LangtonsAnt.Pigment.Wicker

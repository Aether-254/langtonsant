import OrchidDictionary

/-!
# Growth for all read lengths

For any p/q at most sqrt(106/47), the unrestricted number of
compatible words of length n is at least (61/80)(p/q)^n.
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 1000000
variable {p q : Nat}

theorem scale (h : p^2*47≤106*q^2) (n : Nat) :
    61*p^(2*n)≤80*q^(2*n)*count true n := by
  have u := Nat.pow_le_pow_left h n
  rw [Nat.mul_pow,Nat.mul_pow] at u
  rw [Nat.pow_mul,Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) (by decide : 0<47))
  calc
    _ = 61*((p^2)^n*47^n) := by ac_rfl
    _ ≤ 61*(106^n*(q^2)^n) := Nat.mul_le_mul_left _ u
    _ = (61*106^n)*(q^2)^n := by ac_rfl
    _ ≤ (80*47^n*count true n)*(q^2)^n := Nat.mul_le_mul_right _ (rate true n)
    _ = _ := by ac_rfl

theorem exponential (h : p^2*47≤106*q^2) (v : p≤2*q) (n : Nat) :
    61*p^n≤80*q^n*(Prism.tree n).length := by
  obtain ⟨k,e⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  rcases e with rfl|rfl
  · have g : language true true k ⊆ Prism.tree (2*k) :=
      fun _ z => (belongs.mp (even_word z)).1
    have r := (unique _ _ _).length_le_of_subset g
    rw [size] at r
    exact Nat.le_trans (scale h k) (Nat.mul_le_mul_left _ r)
  rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
  calc
    _ ≤ (80*q^(2*k)*count true k)*(2*q) := Nat.mul_le_mul (scale h k) v
    _ = 80*q^(2*k)*q*(2*count true k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (odd_all true k)

theorem growth (n : Nat) :
    61*1501^n≤80*1000^n*(Prism.tree n).length :=
  exponential (by decide) (by decide) n

#print axioms scale
#print axioms exponential
#print axioms growth
end LangtonsAnt.Pigment.Orchid

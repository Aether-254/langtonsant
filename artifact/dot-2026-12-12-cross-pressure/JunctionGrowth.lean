import JunctionInk

/-!
# Explicit polynomial exterior occupation

At width W ≤ 10 the exponent is floor((W-4)/2)+2 using natural
subtraction. A single fifth-power majorant works simultaneously
for every placement and every W ≤ 10.
-/

namespace LangtonsAnt.RangePower.Junction
open Mouth.Local (depth)
noncomputable section

def hubFee (w : Nat) := 16*(w*w)*3^w/(w+3)+1
def constant (w : Nat) := (320+hubFee w)*1693*80^depth w

variable {W w D E z n : Nat} {s : State} {X Y : Int} {A : List Point}

theorem cap (hw : W≤w) (hd : D+1≤20*z) (he : E≤z) (hz : w+3≤z) :
    priceSpan W D E ≤ constant w*z^(depth w+2) := by
  have hp : 16*(W*W)*3^W ≤ hubFee w * z := by
    calc
      _ ≤ 16*(w*w)*3^w := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hw))
        (Nat.pow_le_pow_right (by decide) hw)
      _ ≤ hubFee w*(w+3) := Nat.le_of_lt
        (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega))
      _ ≤ _ := Nat.mul_le_mul_left _ hz
  have hc : 16*D+4+16*(W*W)*3^W ≤ (320+hubFee w)*z := by
    rw [Nat.add_mul];omega
  have hb : (4*D+1)^depth W ≤ (80*z)^depth w := by
    apply Nat.le_trans (Nat.pow_le_pow_left (by omega : 4*D+1≤80*z) _)
    exact Nat.pow_le_pow_right (by omega) (by unfold depth;omega)
  have hh := Nat.mul_le_mul hc
    (Nat.mul_le_mul (by omega : 33*E+83*D+13≤1693*z) hb)
  apply Nat.le_trans hh
  rw [constant,Nat.pow_add,Nat.pow_two z,Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

theorem polynomial (hi : Ink X Y W s n A) (hw : W≤w) (ht : w≤10) :
    n ≤ constant w*(A.length+leaks X Y W s n+w+3)^(depth w+2) := by
  have hh := ink_bound hi
  apply Nat.le_trans (mixed X Y s n (Nat.le_trans hw ht))
  exact cap hw (by unfold extentFee;omega) (by omega) (by omega)

theorem fifth (hi : Ink X Y W s n A) (hw : W≤10) :
    n ≤ (1450*(A.length+leaks X Y W s n+13))^5 := by
  have hh := polynomial hi hw (Nat.le_refl _)
  have he : constant 10 ≤ 1450^5 := by decide
  rw [Nat.mul_pow]
  exact Nat.le_trans hh (Nat.mul_le_mul_right _ he)

theorem finite (hs : ∀ p, s.board p=true → p∈A)
    (X Y : Int) (n : Nat) (hw : W≤10) :
    n ≤ (1450*(A.length+leaks X Y W s n+13))^5 :=
  fifth (fun _ _ _ hp => hs _ hp) hw

theorem simultaneous (hs : ∀ p, s.board p=true → p∈A)
    (k : Nat) (hn : (1450*(A.length+k+13))^5 < n)
    (X Y : Int) (hw : W≤10) : k < leaks X Y W s n := by
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_lt_of_ge (Nat.le_trans (finite hs X Y n hw)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)) hn

end
end LangtonsAnt.RangePower.Junction

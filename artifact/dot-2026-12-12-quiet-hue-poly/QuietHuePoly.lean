import QuietPolyBits

/-!
# The relaxed uniform bit optimum lies in a four-integer interval

Any shared code working for all nonnegative clock schedules needs
at least n−2·floor(log₂(n+2)) bits. The explicit allocation exceeds
this lower bound by at most three. This comparison is not asserted
for the smaller class of physical ant traces.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HueDecode (Clock)
open HuePascal (cap)

theorem rounding {n p : Nat} (h : n+2<2*p) : (n+4)^2<8*p^2 := by
  have hx : (n+4)^2≤(2*p+1)^2 := Nat.pow_le_pow_left (by omega) 2
  obtain ⟨t,rfl⟩ : ∃ t, p=t+2 := ⟨p-2,by omega⟩
  have he : 8*(t+2)^2=(2*(t+2)+1)^2+4*t^2+12*t+7 := by grind
  omega

theorem threshold (n : Nat) : (n+4)^2<8*2^(2*depth n) := by
  rw [Nat.mul_comm 2 (depth n),Nat.pow_mul]
  exact rounding (dyadic n).2

theorem needed {n b : Nat} (hc : cap n≤2^b) : n-2*depth n≤b := by
  have hx : 4*2^n<8*2^(2*depth n+b) := by
    calc
      _ ≤ (n+4)^2*cap n := lower n
      _ ≤ (n+4)^2*2^b := Nat.mul_le_mul_left _ hc
      _ < 8*2^(2*depth n)*2^b := Nat.mul_lt_mul_of_pos_right (threshold n) (Nat.pow_pos (by decide))
      _ = 8*2^(2*depth n+b) := by rw [Nat.pow_add,Nat.mul_assoc]
  by_cases hh : 2*depth n+b<n
  · have ht := Nat.pow_le_pow_right (by decide : 0<2) (show 2*depth n+b+1≤n by omega)
    rw [Nat.pow_succ] at ht
    omega
  omega

theorem relaxed (o : Clock) (a n : Nat) :
    ∀ A B, HueBallot.Covers o A B a n (2^bits n) :=
  (HuePascal.optimal o a n _).mpr (allocation n)

theorem near {o : Clock} {a n b : Nat}
    (h : ∀ A B, HueBallot.Covers o A B a n (2^b)) :
    n-2*depth n≤b ∧ bits n≤b+3 := by
  have ht := needed ((HuePascal.optimal o a n _).mp h)
  exact ⟨ht,by unfold bits;omega⟩

end LangtonsAnt.BlackCountBound.Sluice.HuePoly

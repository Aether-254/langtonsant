import ConeQuarter

/-!
# Closed-form pointwise pressure on the rim

At budget 2c+b (b = 0 or 1), the two candidate maxima correspond to
d = c and d = c−1. A smaller d buys two more ray sites but halves the
exponential allowance. The bound is for all windows, including K = 0.
-/

namespace LangtonsAnt.RangePower.Root.Cone
open Patch (Guard)
noncomputable section

def tariff (c b : Nat) :=
  max (1+b*(2^(c+1)-1)) (1+(b+2)*(2^c-1))

def factor (m : Nat) := tariff ((m-1)/4) (((m-1)/2)%2)

def threshold (m K : Nat) := 1 + 2*((2*K+1)*factor m)

variable {a b c d m K n : Nat} {A : List Point} {p : Point} {s : State}

private theorem linear (e b : Nat) : 2*e+b+2 ≤ (b+2)*2^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

theorem optimize (hb : b ≤ 1) (h : a+2*d ≤ 2*c+b) :
    1+a*(2^(d+1)-1) ≤ tariff c b := by
  unfold tariff
  by_cases hd : c ≤ d
  · have hx : c=d := by omega
    subst d
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show a≤b by omega)) _)
      (Nat.le_max_left _ _)
  · let e := c-(d+1)
    have he : c=e+(d+1) := by unfold e;omega
    have hm : a ≤ 2*e+b+2 := by omega
    have ht := Nat.mul_le_mul_right (2^(d+1)) (linear e b)
    rw [Nat.mul_assoc,←Nat.pow_add,←he] at ht
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2^(d+1)-1) hm) 1)
    rw [Nat.mul_sub (2*e+b+2),Nat.mul_sub (b+2),Nat.mul_one,Nat.mul_one]
    omega

theorem allowed (h : 2*(2*d+a) ≤ m-1) :
    1+a*(2^(d+1)-1) ≤ factor m :=
  optimize (by omega) (by omega)

private theorem collect (h : n + 2*(a*(2*K+1)) ≤ 4*K+3 + 4*(a*cap K d))
    (hb : 2*(2*d+a) ≤ m-1) : n ≤ threshold m K := by
  have he := Nat.mul_le_mul_left (2*K+1) (allowed hb)
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_sub,Nat.mul_one,
    Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (2*K+1) a,Nat.mul_assoc a (2*K+1)] at he
  unfold cap at h
  unfold threshold
  omega

theorem bound_le (g : Guard s n A K) (hp : p∈A) (hm : A.length≤m) :
    visits s n p ≤ threshold m K := by
  obtain ⟨t,B,q,gt,hq,_,hv,hw⟩ := choose g hp
  rw [←hv]
  exact collect (quadrant gt hq (Nat.le_refl _))
    (Nat.le_trans hw (Nat.sub_le_sub_right hm _))

theorem bound (g : Guard s n A K) (hp : p∈A) :
    visits s n p ≤ threshold A.length K :=
  bound_le g hp (Nat.le_refl _)

end
end LangtonsAnt.RangePower.Root.Cone

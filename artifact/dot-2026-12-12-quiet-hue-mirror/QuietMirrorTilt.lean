import QuietMirrorCode

/-!
# Tilting the mask volume

With an integer t≥1 each of the at most k marks may pay a
factor t. This gives an entirely integral estimate, suitable
for a linear cap k≤n/d as well as a fixed cap.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMirror
open Pigment.Gloss (volume)

variable {t n k d c A B x y : Nat}

theorem volume_tilt (ht : 0<t) (n k : Nat) :
    t^n*volume n k≤(t+1)^n*t^k := by
  induction n generalizing k with
  | zero =>
    simp only [volume,Nat.pow_zero,Nat.one_mul]
    exact Nat.pow_pos ht
  | succ n ih =>
    cases k with
    | zero =>
      rw [volume,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
      exact Nat.pow_le_pow_left (by omega) _
    | succ k =>
      rw [volume,Nat.pow_succ t n]
      calc
        _ = t*(t^n*volume n (k+1))+t*(t^n*volume n k) := by grind
        _ ≤ t*((t+1)^n*t^(k+1))+t*((t+1)^n*t^k) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))
        _ = (t+1)^(n+1)*t^(k+1) := by rw [Nat.pow_succ,Nat.pow_succ];grind

theorem tilt (ht : 0<t) (n k : Nat) :
    (10*t)^n*size n k≤7*(17*(t+1))^n*t^k := by
  calc
    _ = t^n*(10^n*size n k) := by rw [Nat.mul_pow];ac_rfl
    _ ≤ t^n*(7*17^n*volume n k) := Nat.mul_le_mul_left _ (price n k)
    _ = 7*17^n*(t^n*volume n k) := by ac_rfl
    _ ≤ 7*17^n*((t+1)^n*t^k) := Nat.mul_le_mul_left _ (volume_tilt ht n k)
    _ = 7*(17*(t+1))^n*t^k := by rw [Nat.mul_pow];ac_rfl

theorem block (ht : 0<t) (hxy : x≤y) (hp : t*c*x^d≤y^d) (hk : k≤n/d) :
    t^k*c^(n/d)*x^n≤y^n := by
  have hh : d*(n/d)+n%d=n := by rw [Nat.add_comm,Nat.mod_add_div]
  calc
    _ ≤ t^(n/d)*c^(n/d)*x^n := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hk))
    _ = (t*c*x^d)^(n/d)*x^(n%d) := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc _ (x^_) (x^_),←Nat.pow_add,hh]
    _ ≤ (y^d)^(n/d)*y^(n%d) := Nat.mul_le_mul (Nat.pow_le_pow_left hp _)
      (Nat.pow_le_pow_left hxy _)
    _ = y^n := by rw [←Nat.pow_mul,←Nat.pow_add,hh]

theorem rate (ht : 0<t) (hd : 0<d) (hx : 17*(t+1)*B≤10*t*A)
    (hp : t*c*(17*(t+1)*B)^d≤(10*t*A)^d) (hk : d*k≤n) :
    B^n*size n k*c^(n/d)≤7*A^n := by
  have hb := block ht hx hp ((Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm];exact hk))
  apply Nat.le_of_mul_le_mul_left (c:=(10*t)^n) _ (Nat.pow_pos (Nat.mul_pos (by decide) ht))
  calc
    _ = B^n*((10*t)^n*size n k)*c^(n/d) := by ac_rfl
    _ ≤ B^n*(7*(17*(t+1))^n*t^k)*c^(n/d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tilt ht n k))
    _ = 7*(t^k*c^(n/d)*(17*(t+1)*B)^n) := by rw [Nat.mul_pow (17*(t+1)) B];ac_rfl
    _ ≤ 7*(10*t*A)^n := Nat.mul_le_mul_left _ hb
    _ = (10*t)^n*(7*A^n) := by rw [Nat.mul_pow];ac_rfl

end LangtonsAnt.BlackCountBound.Sluice.HueMirror

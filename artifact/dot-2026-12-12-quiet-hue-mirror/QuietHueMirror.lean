import QuietMirrorTilt

/-!
# Linear endpoint caps below the full binary rate

Two instances of the general symbolic tilt. They use a single
message for the full bracket and require only the two scalar
endpoint distances. The bound is sufficient, not a lower bound.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMirror
open HueMarks (Limited)

variable {n k : Nat}

theorem twenty_seven (hk : 27*k≤n) : 125^n*size n k≤7*249^n := by
  have h := rate (A:=249) (B:=125) (t:=26) (c:=1) (d:=27)
    (by decide) (by decide) (by decide) (by decide) hk
  simpa using h

theorem thirty_two (hk : 32*k≤n) : size n k*2^(n/32)≤7*2^n := by
  have h := rate (A:=2) (B:=1) (t:=31) (c:=2) (d:=32)
    (by decide) (by decide) (by decide) (by decide) hk
  simpa using h

theorem rational (hk : 27*k≤n) : Limited n k (7*249^n/125^n) := by
  apply (limited n k).mono
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<125))).mpr
  rw [Nat.mul_comm]
  exact twenty_seven hk

theorem binary (hk : 32*k≤n) : size n k≤2^(n+3-n/32) := by
  apply Nat.le_of_mul_le_mul_right (c:=2^(n/32)) _ (Nat.pow_pos (by decide))
  rw [←Nat.pow_add,Nat.sub_add_cancel (by omega),Nat.pow_add]
  have := thirty_two hk
  omega

theorem allocation (hk : 32*k≤n) : Limited n k (2^(n+3-n/32)) :=
  (limited n k).mono (binary hk)

theorem sparse (n : Nat) : Limited n (n/32) (2^(n+3-n/32)) :=
  allocation (by omega)

end LangtonsAnt.BlackCountBound.Sluice.HueMirror

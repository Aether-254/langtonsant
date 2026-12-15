import PascalWeights

/-!
# A dyadic bound on Pascal coefficients

No real-valued logarithm or factorial estimates are needed.
-/

namespace LangtonsAnt.RangePower.Pascal

theorem cup (a b r : Nat) : paths a b * r^a ≤ (r+1)^(a+b) := by
  induction a generalizing b with
  | zero => rw [paths,Nat.pow_zero,Nat.mul_one];exact Nat.pow_pos (by omega)
  | succ a ih =>
    induction b with
    | zero =>
      rw [zero_right,Nat.one_mul,Nat.add_zero]
      exact Nat.pow_le_pow_left (by omega) _
    | succ b ih' =>
      rw [paths,Nat.add_mul,Nat.pow_succ r,←Nat.mul_assoc]
      rw [show a+1+(b+1)=a+1+b+1 by omega,Nat.pow_succ (r+1) (a+1+b),Nat.mul_add,
        Nat.mul_one]
      rw [show a+1+b=a+(b+1) by omega] at ih' ⊢
      rw [Nat.pow_succ r] at ih'
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (ih (b+1))) ih'

theorem crude (a b : Nat) : paths a b ≤ 2^(a+b) := by
  have h := cup a b 1
  rwa [Nat.one_pow,Nat.mul_one] at h

private theorem fraction (r i : Nat) (hi : i≤r) :
    (r+1)^i*(r-i) ≤ r^i*r := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hm : (r+1)*(r-(i+1)) ≤ (r-i)*r := by
      rw [Nat.succ_mul,show r-i=r-(i+1)+1 by omega,Nat.succ_mul,Nat.mul_comm r];omega
    rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_assoc _ (r+1)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (ih (by omega))

theorem one_bit (d : Nat) (hd : 0<d) : (d*2+1)^(d*2) ≤ 4*(d*2)^(d*2) := by
  have hm := fraction (d*2) d (by omega)
  have hh : (d*2+1)^d ≤ (d*2)^d*2 := by
    rw [show d*2-d=d by omega, Nat.mul_comm d 2,←Nat.mul_assoc] at hm
    rw [Nat.mul_comm d 2]
    exact Nat.le_of_mul_le_mul_right hm hd
  rw [Nat.pow_mul,Nat.pow_mul,Nat.mul_comm 4]
  have ht := Nat.pow_le_pow_left hh 2
  rw [Nat.mul_pow] at ht
  exact ht

theorem powered_fraction (a r b : Nat) (hr : 0<r) (ha : a≤r*b)
    (hg : (r+1)^r ≤ 4*r^r) : (r+1)^a ≤ 4^b*r^a := by
  let d := r*b-a
  have hh : a+d=r*b := by unfold d;omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=d) hr)
  rw [Nat.mul_assoc,←Nat.pow_add,hh]
  calc
    _ ≤ (r+1)^a*(r+1)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((r+1)^r)^b := by rw [←Nat.pow_add,hh,Nat.pow_mul]
    _ ≤ (4*r^r)^b := Nat.pow_le_pow_left hg _
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul]

theorem dyadic (a b j : Nat) (ha : a ≤ 2^(j+1)*b) :
    paths a b ≤ 2^((j+4)*b) := by
  let r := 2^(j+1)
  have hr : 0<r := Nat.pow_pos (by decide)
  have hu := powered_fraction a r b hr ha (by
    unfold r
    rw [Nat.pow_succ _ j]
    exact one_bit _ (Nat.pow_pos (by decide)))
  have h : r+1 ≤ 2^(j+2) := by
    rw [Nat.pow_succ 2 (j+1)];unfold r at *;omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=a) hr)
  calc
    _ ≤ (r+1)^(a+b) := cup a b r
    _ = (r+1)^a*(r+1)^b := Nat.pow_add _ _ _
    _ ≤ (4^b*r^a)*(2^(j+2))^b := Nat.mul_le_mul hu (Nat.pow_le_pow_left h b)
    _ = _ := by
      change ((2^2)^b*r^a)*(2^(j+2))^b=_
      rw [Nat.mul_right_comm,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.add_mul]
      rw [show 2+(j+2)=j+4 by omega]

end LangtonsAnt.RangePower.Pascal

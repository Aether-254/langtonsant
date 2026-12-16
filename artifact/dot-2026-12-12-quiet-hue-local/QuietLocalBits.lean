import QuietLocalWeight

/-!
# Fixed-width conversion including empty tables

n is the real bracket length. t can be smaller and is used
only for the second price. The reflection saving depends on
n>0; zero caps are treated explicitly.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open HuePair (multiplier)
open Pigment.Prism (span)

variable {n d t k b c : Nat}

theorem no_queries (hn : 0<n) (hz : d=0 ∨ t=0) : size n d t k=0 := by
  have he : table n d t=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have ha := (selected.mp hw).2
    have hm : 0<span w := by
      obtain ⟨s,rfl⟩ := Pigment.Prism.tree_iff.mp (included hw)
      rw [Pigment.Prism.length]
      exact positive s 0 hn
    have hp := HuePair.parts (HuePair.parity w)
    rw [HuePair.width] at hp
    unfold weight at ha
    omega
  rw [price,he]
  rfl

theorem drop (h : multiplier n*size n d t k≤2^c) :
    size n d t k≤2^(c-1) := by
  by_cases hn : n=0
  · rw [hn,zero]
    exact Nat.pow_pos (by decide)
  rw [multiplier,ite_eq_right hn] at h
  cases c with
  | zero => rw [Nat.pow_zero] at h;omega
  | succ c =>
    rw [Nat.pow_succ] at h
    rw [Nat.add_sub_cancel]
    omega

theorem distinct_bits (n d t k : Nat) : size n d t k≤2^(2*d-1) :=
  drop (span_price _ _ _ _)

theorem saving (n d : Nat) (h : 7*k+5*b≤2*t) :
    multiplier n*size n d t k*2^b≤2^t := by
  apply HuePoly.root
  apply Nat.le_of_mul_le_mul_left (c:=7^t) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_pow (multiplier n*size n d t k),←Nat.mul_assoc]
  calc
    _ ≤ 16^t*7^k*(2^b)^2 := Nat.mul_le_mul_right _ (slot_price n d t k)
    _ = 4^(t+b)*7^k*(2^t)^2 := by
      rw [HuePoly.square,HuePoly.square,Nat.pow_add,show (16:Nat)=4*4 by decide,Nat.mul_pow]
      ac_rfl
    _ ≤ 7^t*(2^t)^2 := Nat.mul_le_mul_right _ (HuePair.factor h)

theorem reduced_bits (n d : Nat) (h : 7*k+5*b≤2*t) :
    size n d t k≤2^(t-1-b) := by
  rw [show t-1-b=t-b-1 by omega]
  apply drop
  apply Nat.le_of_mul_le_mul_right (c:=2^b) _ (Nat.pow_pos (by decide))
  rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : b≤t)]
  exact saving n d h

theorem combined (n d : Nat) (h : 7*k+5*b≤2*t) :
    size n d t k≤2^(min (2*d) (t-b)-1) := by
  by_cases hx : 2*d≤t-b
  · rw [Nat.min_eq_left hx]
    exact distinct_bits _ _ _ _
  rw [Nat.min_eq_right (Nat.le_of_not_le hx),show t-b-1=t-1-b by omega]
  exact reduced_bits n d h

end LangtonsAnt.BlackCountBound.Sluice.HueLocal

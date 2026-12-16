import QuietPairLabels

/-!
# Exact mask price per collision pattern

With r odd-visit and e even-visit sites, first pay r. Each odd
site permits either bit. At most floor((k−r)/2) even sites can
be marked, giving a truncated binomial factor.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open Pigment.Gloss (volume)
open HueMarks (Word)

def toll (r e k : Nat) :=
  if r≤k then 2^r*volume e ((k-r)/2) else 0

theorem more_odd (r e k : Nat) :
    toll (r+1) e k=(if k=0 then 0 else 2*toll r e (k-1)) := by
  by_cases hh : r+1≤k
  · rw [toll,ite_eq_left hh,ite_eq_right (by omega : k≠0),toll,
      ite_eq_left (by omega : r≤k-1),show k-(r+1)=k-1-r by omega,Nat.pow_succ]
    ac_rfl
  rw [toll,ite_eq_right hh]
  split
  · rfl
  rw [toll,ite_eq_right (by omega : ¬r≤k-1),Nat.mul_zero]

theorem more_even (r e k : Nat) :
    toll r (e+1) k=toll r e k+(if k<2 then 0 else toll r e (k-2)) := by
  by_cases hh : r+2≤k
  · have he : (k-r)/2=(k-2-r)/2+1 := by omega
    rw [toll,toll,ite_eq_right (by omega : ¬k<2),toll,
      ite_eq_left (by omega : r≤k),ite_eq_left (by omega : r≤k),
      ite_eq_left (by omega : r≤k-2),he,volume,Nat.mul_add]
  have hz : (if k<2 then 0 else toll r e (k-2))=0 := by
    split
    · rfl
    rw [toll,ite_eq_right (by omega : ¬r≤k-2)]
  rw [hz]
  simp [toll,show (k-r)/2=0 by omega]

theorem exact_toll (p : Word) (k : Nat) :
    (labels p k).length=toll (p.count true) (p.count false) k := by
  induction p generalizing k with
  | nil => simp [labels,toll,volume]
  | cons b p ih =>
    cases b
    · simp only [labels,List.count_cons]
      simp only [ite_true,beq_self_eq_true,
        List.length_append,List.length_map,ih]
      rw [more_even]
      split <;> simp [ih]
    simp only [labels,List.count_cons]
    simp only [beq_self_eq_true,ite_true]
    rw [more_odd]
    split <;> simp [ih,Nat.two_mul]

end LangtonsAnt.BlackCountBound.Sluice.HuePair

import PassageExamples

/-!
# Inverting the whole branching loss

The total deficit through depth k costs only two units in the base of
the power threshold for the single last level. At the previous level
one can square that base, absorbing both lower-order sums at once.
-/
namespace LangtonsAnt.FinitePassage.Catalogue

theorem cap_scale {N a h : Nat} (hN : a^(2^h)≤N) :
    a*branchCap N h≤N := by
  have hp := Nat.two_pow_pos h
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hp)).mp
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul hN (branchCap_power N h))
  rw [Nat.mul_comm,←Nat.pow_succ,show Nat.succ (2^h-1)=2^h by omega]
  exact Nat.le_refl _

theorem few_le_deficit (N k : Nat) : fewCap N k≤deficit N k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => rw [deficit];omega

private theorem absorb {a N r v w : Nat} (ha : 2≤a)
    (hh : a*r≤N) (hv : (a*a-2)*v≤N) (hw : w≤r+2*v) :
    (a-2)*w ≤ N := by
  have hm : a*(a-2)≤a*a-2 := by rw [Nat.mul_sub_left_distrib];omega
  have hv' := Nat.le_trans (Nat.mul_le_mul_right v hm) hv
  apply Nat.le_of_mul_le_mul_left _ (show 0<a by omega)
  rw [←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hw)
  rw [Nat.mul_add,Nat.mul_right_comm a (a-2) r,
    Nat.mul_left_comm (a*(a-2)) 2 v]
  have hn := Nat.mul_le_mul_right N ha
  have he := Nat.mul_le_mul_right (a-2) hh
  rw [Nat.mul_sub_left_distrib N, Nat.mul_comm N a] at he
  omega

theorem deficit_scale {N a k : Nat} (ha : 2≤a) (hN : a^(2^(k-1))≤N) :
    (a-2)*deficit N k ≤ N := by
  induction k generalizing a with
  | zero => simp [deficit]
  | succ k ih =>
    rw [Nat.succ_sub_one] at hN
    have hm := cap_scale hN
    refine absorb (v := deficit N k) ha hm ?_ ?_
    · cases k with
      | zero => simp [deficit]
      | succ k =>
        have hsq : 2≤a*a := Nat.le_trans ha (Nat.le_mul_of_pos_right _ (by omega))
        refine ih hsq ?_
        rw [Nat.succ_sub_one,←Nat.pow_two,←Nat.pow_mul,Nat.mul_comm 2,←Nat.pow_succ]
        exact hN
    · have ht := few_le_deficit N k
      rw [deficit,fewCap];omega

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.cap_scale
#print axioms LangtonsAnt.FinitePassage.Catalogue.few_le_deficit
#print axioms LangtonsAnt.FinitePassage.Catalogue.deficit_scale

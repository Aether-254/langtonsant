import SuffixBalance

/-!
# Comparison to the full binary denominator

A five-read word must avoid the four impossible equal-color
returns around a unit square. Test all 32 binary words only
against the CALYX circle condition; no read tree is evaluated.
-/

namespace LangtonsAnt.BlackCountBound.Lexicon

def candidates (W : Nat) :=
  (memoryWords [false,true] W).filter (fun w => !Pigment.Calyx.circle w)

theorem candidate_bound (W : Nat) : count W ≤ (candidates W).length := by
  apply (Pigment.Prism.unique W).length_le_of_subset
  intro w hw
  have h := Pigment.Calyx.physical hw [] w [] (by simp)
  refine List.mem_filter.mpr ⟨?_,by simp [h]⟩
  obtain ⟨s,rfl⟩ := Pigment.Prism.tree_iff.mp hw
  have ht := readSuffix_mem s W W
  rwa [←repr,Nat.sub_self,run_zero] at ht

theorem five : count 5≤28 :=
  Nat.le_trans (candidate_bound 5) (by decide)

theorem seven_eighths {W : Nat} (hW : 5≤W) :
    8*count W≤7*2^W := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hW
  have ht : count (5+k) ≤ count 5*count k := Pigment.Calyx.product _ _
  have hu := Nat.le_trans ht (Nat.mul_le_mul five (binary k))
  rw [Nat.pow_add]
  omega

theorem strict_discount {W : Nat} (hW : 5≤W) :
    count W<2^W := by
  have ht := seven_eighths hW
  have hp : 0<2^W := Nat.pow_pos (by decide)
  omega

theorem geometric_discount {W : Nat} (hW : 17≤W) :
    geometric W<2^W := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10))).mpr
  rw [←Nat.mul_pow]
  change 14*17^W<20^W
  induction hW with
  | refl => decide
  | step _ ih =>
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem compare (s : State) (W n : Nat) : n/2^W ≤ n/count W :=
  Nat.div_le_div_left (binary W) (positive s W)

end LangtonsAnt.BlackCountBound.Lexicon

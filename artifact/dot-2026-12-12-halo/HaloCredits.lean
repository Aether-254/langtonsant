import HaloBounds
import HaloMachine

/-!
# Five packed traffic inequalities

The five base-128 digits of the live register are the affine budgets
below. Genuine traffic keeps every digit below 64. Testing bit six of
each digit therefore never discards a genuine continuation. At a west
return the same test is applied after adding one to all four counts.
-/

namespace LangtonsAnt.FreshPieces.Halo

variable {c q v w : Nat}

theorem register (c q v w : Nat) :
    pack c q v w = 128*(128*(128*(128*(14+3*c+q)+(25+c+q+v))+
      (52+w))+(25+2*c+v))+(47+q) := by
  unfold pack code
  omega

theorem Credits.unpack (h : Credits c q v w) :
    pack c q v w%128-47=q ∧
    (pack c q v w/128)%128-25-2*c=v ∧
    (pack c q v w/16384)%128-52=w := by
  unfold Credits at h
  have h₀ : 47+q<128 := by omega
  have h₁ : 25+2*c+v<128 := by omega
  have h₂ : 52+w<128 := by omega
  rw [show (16384:Nat)=128*128 by decide, ←Nat.div_div_eq_div_mul, register]
  simp only [Nat.mul_add_mod_self_left,Nat.mul_add_div (show (128:Nat)>0 by decide),
    Nat.div_eq_of_lt h₀,Nat.div_eq_of_lt h₁,Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt h₂,Nat.add_zero]
  omega

private theorem digit_ok {j n : Nat} (h : n < 64) :
    (128*j+n).testBit 6 = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide ((128*j+n)/64%2=1)=false
  simp only [decide_eq_false_iff_not]
  omega

private theorem digit_shift {j n i : Nat} (h : n < 64) :
    (128*j+n).testBit (i+7) = j.testBit i := by
  have h' : n<2^7 := by change n<128;omega
  exact (Nat.testBit_two_pow_mul_add j h' (i+7)).trans (by rw [ite_eq_right (by omega : ¬i+7<7),Nat.add_sub_cancel])

theorem Credits.clear (h : Credits c q v w) : pack c q v w &&& 17315143744 = 0 := by
  unfold Credits at h
  have h₀ : 47+q<64 := by omega
  have h₁ : 25+2*c+v<64 := by omega
  have h₂ : 52+w<64 := by omega
  have h₃ : 25+c+q+v<64 := by omega
  have h₄ : 14+3*c+q<64 := by omega
  have hm : 17315143744 = (2^6 ||| 2^13 ||| 2^20 ||| 2^27 ||| 2^34 : Nat) := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases ht : (17315143744:Nat).testBit i=true
  · rw [ht,Bool.and_true,register]
    rw [hm] at ht
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht with (((hi|hi)|hi)|hi)|hi <;> subst i
    · exact digit_ok h₀
    · rw [digit_shift (i:=6) h₀,digit_ok h₁]
    · rw [digit_shift (i:=13) h₀,digit_shift (i:=6) h₁,digit_ok h₂]
    · rw [digit_shift (i:=20) h₀,digit_shift (i:=13) h₁,digit_shift (i:=6) h₂,digit_ok h₃]
    · rw [digit_shift (i:=27) h₀,digit_shift (i:=20) h₁,digit_shift (i:=13) h₂,
        digit_shift (i:=6) h₃]
      simpa only [Nat.mul_zero,Nat.zero_add] using digit_ok (j:=0) h₄
  · rw [Bool.eq_false_iff.mpr ht,Bool.and_false]

theorem Credits.no_over (h : Credits c q v w) : over (pack c q v w)=false := by
  simp [over,h.clear]

theorem pack_advance (c q v w k r t u : Nat) :
    pack c q v w + code k r t u = pack (c+k) (q+r) (v+t) (w+u) := by
  unfold pack code
  omega

theorem pack_west (c q v w : Nat) :
    pack c q v w+1080050049 = pack (c+1) (q+1) (v+1) (w+1) := by
  unfold pack code
  omega

#print axioms Credits.unpack
#print axioms Credits.clear

end LangtonsAnt.FreshPieces.Halo

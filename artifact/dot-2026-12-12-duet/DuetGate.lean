import TwelveEnergyVector
import WesternGate

/-!
# A width-14 gate on a fresh two-column frontier

Only two active columns occur at this cut. The four row signatures
sample at most heights 1..5 in them. Thus the checked width-12
launch vectors can be reused with a fourfold lane expansion.
-/
namespace LangtonsAnt.ExposedColumn.Duet
open Twelve Twelve.Western RimMask
open Twelve.Energy (Kind arrival vectorBy licensed)

private theorem alt_more (f : Nat → Bool) (k : Nat) :
    alt (k+1) f = alt k f + charge k (f k) := by
  simp [alt,List.range_succ]

private theorem bit_far {b i : Nat} (hb : b < 2^15) (hi : 15 ≤ i) :
    b.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))

theorem short_sum {a b j : Nat} (ha : a < 2^15) (hb : b < 2^15) (hj : j ≤ 4) :
    wideSum 14 (2^15*b+a) j = eastSum (2^13*(b%2^13)+a%2^13) j := by
  let f (i : Nat) := if j ≤ i then (2^15*b+a).testBit (15*(i-j)+i) else false
  have high (i : Nat) (hi : 13 ≤ i) : f i = false := by
    unfold f
    rw [ite_eq_left (by omega),Nat.testBit_two_pow_mul_add _ ha,ite_eq_right (by omega),
        bit_far hb (by omega)]
  change alt (13+1+1) f = _
  rw [alt_more,alt_more,high 13 (by decide),high 14 (by decide)]
  simp only [charge,Bool.false_eq_true,ite_false,Int.add_zero]
  unfold alt eastSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  apply congrArg (charge i)
  dsimp only [f]
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji,ite_eq_left hji,Nat.testBit_two_pow_mul_add _ ha,
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos 13))]
    by_cases he : i = j
    · subst i
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,ite_eq_left h,
        ite_eq_left (show j<15 by omega),Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.testBit_mod_two_pow]
    by_cases hn : i=j+1
    · rw [show 15*(i-j)+i-15=i by omega,show 13*(i-j)+i-13=i by omega]
      simp [h]
    rw [bit_far hb (by omega),decide_eq_false (by omega : ¬13*(i-j)+i-13<13)]
    rfl
  · rw [ite_eq_right hji,ite_eq_right hji]

def expand (T : Nat) : Nat :=
  T ||| (T <<< 8192) ||| (T <<< 16384) ||| (T <<< 24576)

theorem expand_test {a T : Nat} (ha : a < 32768)
    (h : T.testBit (a % 8192) = true) : (expand T).testBit a = true := by
  simp only [expand,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases h₀ : a<8192
  · exact .inl (.inl (.inl (by rwa [Nat.mod_eq_of_lt h₀] at h)))
  by_cases h₁ : a<16384
  · exact .inl (.inl (.inr ⟨by omega,by rwa [show a-8192 = a%8192 by omega]⟩))
  by_cases h₂ : a<24576
  · exact .inl (.inr ⟨by omega,by rwa [show a-16384 = a%8192 by omega]⟩)
  exact .inr ⟨by omega,by rwa [show a-24576 = a%8192 by omega]⟩

def legalVector (k : Kind) (b e : Nat) : Nat :=
  expand (vectorBy k (tailSig (b%2^13)) e)

theorem legal_test {a b e : Nat} {h : Int} (ha : a < 2^15) (hb : b < 2^15)
    (hc : canLaunch 14 (2^15*b+a) h e = true) :
    (legalVector (arrival h) b e).testBit a = true := by
  have ht : (arrival h).table = select h := by
    unfold arrival select
    split <;> first | rfl | split <;> rfl
  have hn : arrival h ≠ .plain := by unfold arrival; split <;> first | decide | split <;> decide
  apply expand_test ha
  rw [Energy.vector_exact (a:=a%2^13) _ (Nat.mod_lt _ (Nat.two_pow_pos 13)),
      licensed,ite_eq_right hn,ht]
  unfold canLaunch fingerprint at hc
  rw [short_sum ha hb (by decide : 1≤4),short_sum ha hb (by decide : 2≤4),
      short_sum ha hb (by decide : 3≤4),short_sum ha hb (by decide : 4≤4)] at hc
  exact hc

#print axioms legal_test
end LangtonsAnt.ExposedColumn.Duet


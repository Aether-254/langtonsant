import DuetSound

/-!
# The width-fourteen launch vector on three active columns

Only heights at most six can affect a western fingerprint. Separate
column truncations allow the verified 13-stride vectors to be reused.
-/
namespace LangtonsAnt.ExposedColumn.Trio
open Twelve Twelve.Western RimMask Duet
open Twelve.Energy (Kind arrival vectorBy licensed)

private theorem alt_more (f : Nat → Bool) (k : Nat) :
    alt (k+1) f = alt k f + charge k (f k) := by
  simp [alt,List.range_succ]

private theorem bit_far {b i : Nat} (hb : b < 2^15) (hi : 15 ≤ i) :
    b.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))

def trim (b c : Nat) := 2^13*(c%2^13)+b%2^13
def join (b c : Nat) := 2^15*c+b

theorem short_sum {a b c j : Nat}
    (ha : a < 2^15) (hb : b < 2^15) (hc : c < 2^15) (hj : j ≤ 4) :
    wideSum 14 (join a (join b c)) j = eastSum (2^13*(trim b c)+a%2^13) j := by
  unfold join trim
  let f (i : Nat) :=
    if j ≤ i then (2^15*(2^15*c+b)+a).testBit (15*(i-j)+i) else false
  have high (i : Nat) (hi : 13 ≤ i) : f i = false := by
    unfold f
    rw [ite_eq_left (by omega),Nat.testBit_two_pow_mul_add _ ha,ite_eq_right (by omega),
        Nat.testBit_two_pow_mul_add _ hb,ite_eq_right (by omega),bit_far hc (by omega)]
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
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.testBit_two_pow_mul_add _ hb,
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos 13))]
    by_cases hn : i=j+1
    · rw [show 15*(i-j)+i-15=i by omega,show 13*(i-j)+i-13=i by omega]
      simp only [ite_eq_left h,ite_eq_left (show i<15 by omega),Nat.testBit_mod_two_pow,
        decide_eq_true h,Bool.true_and]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.testBit_mod_two_pow]
    by_cases hn' : i=j+2
    · rw [show 15*(i-j)+i-15-15=i by omega,show 13*(i-j)+i-13-13=i by omega]
      simp [h]
    rw [bit_far hc (by omega),decide_eq_false (by omega : ¬13*(i-j)+i-13-13<13)]
    rfl
  · rw [ite_eq_right hji,ite_eq_right hji]

def permission (k : Kind) (b c e : Nat) : Nat :=
  expand (vectorBy k (tailSig (trim b c)) e)

theorem permission_test {a b c e : Nat} {h : Int}
    (ha : a < 2^15) (hb : b < 2^15) (hc : c < 2^15)
    (hl : canLaunch 14 (join a (join b c)) h e = true) :
    (permission (arrival h) b c e).testBit a = true := by
  have ht : (arrival h).table = select h := by
    unfold arrival select
    split <;> first | rfl | split <;> rfl
  have hn : arrival h ≠ .plain := by unfold arrival; split <;> first | decide | split <;> decide
  apply expand_test ha
  rw [Energy.vector_exact (a:=a%2^13) _ (Nat.mod_lt _ (Nat.two_pow_pos 13)),
      licensed,ite_eq_right hn,ht]
  unfold canLaunch fingerprint at hl
  rw [short_sum ha hb hc (by decide : 1≤4),short_sum ha hb hc (by decide : 2≤4),
      short_sum ha hb hc (by decide : 3≤4),short_sum ha hb hc (by decide : 4≤4)] at hl
  exact hl

#print axioms permission_test
end LangtonsAnt.ExposedColumn.Trio

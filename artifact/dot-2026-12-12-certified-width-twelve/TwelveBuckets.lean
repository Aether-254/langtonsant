import TenBits
import TenPair

/-!
Column-wide verification of paired transitions in span twelve.  A lane
is an 8192-bit set of first-column masks; all eligible masks make the
same transition whenever the two inspected read bits agree.
-/
namespace LangtonsAnt.Twelve
open WidthTen (dy pairStep pull pull_test stripes stripes_test)

def ports : List Int := [2,4,6,8,10,12]

def guardBits (i : Nat) (u : Bool) : Nat :=
  if u then stripes 13 i else (2^8192-1) ^^^ stripes 13 i

theorem guardBits_test {i a : Nat} {u : Bool} (ha : a < 8192) (hu : a.testBit i = u) :
    (guardBits i u).testBit a = true := by
  cases u <;> simp only [guardBits,ite_true, Bool.false_eq_true, ite_false,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true ha,stripes_test 13 i a ha,hu] <;> rfl

def bucket (S T i j : Nat) (u v : Bool) : Bool :=
  let M := S &&& guardBits i u &&& guardBits j v
  M &&& pull i u (pull j v T) == M

theorem bucket_sound {S T i j a : Nat} {u v : Bool} (hc : bucket S T i j u v = true)
    (hij : i ≠ j) (ha : a < 8192) (hS : S.testBit a = true)
    (hu : a.testBit i = u) (hv : a.testBit j = v) :
    T.testBit (a ^^^ 2^i ^^^ 2^j) = true := by
  have h' := congrArg (fun m => Nat.testBit m a) (beq_iff_eq.mp hc)
  have hv' : (a ^^^ 2^i).testBit j = v := by simp [hv,Nat.testBit_two_pow_of_ne hij]
  simpa only [Nat.testBit_and, hS, guardBits_test ha hu, guardBits_test ha hv, Bool.true_and,
    pull_test hu, pull_test hv'] using h'

structure Lanes where
  w : Nat
  e2 : Nat
  e4 : Nat
  e6 : Nat
  e8 : Nat
  e10 : Nat
  e12 : Nat
  deriving Repr, Inhabited

def Lanes.east (L : Lanes) (y : Int) : Nat :=
  if y = 2 then L.e2 else if y = 4 then L.e4 else if y = 6 then L.e6
  else if y = 8 then L.e8 else if y = 10 then L.e10 else if y = 12 then L.e12 else 0

def Lanes.target (L : Lanes) (d : Direction) (y : Int) : Nat :=
  if d = .east then L.east y else L.w

theorem Lanes.east_mem {L : Lanes} {y : Int} {a : Nat} (h : (L.east y).testBit a = true) :
    y ∈ ports := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  unfold east at h
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | simp at h

def transferBucket (S : Nat) (L : Lanes) (y : Int) (d : Direction) (u v : Bool) : Bool :=
  let j := y + dy (turn u d)
  let e := turn v (turn u d)
  let z := j + dy e
  if j < 0 ∨ 12 < j ∨ z < 0 ∨ 12 < z then true
  else bucket S (L.target e z) y.toNat j.toNat u v

def transfer (S : Nat) (L : Lanes) (y : Int) (d : Direction) : Bool :=
  transferBucket S L y d false false && transferBucket S L y d false true &&
  transferBucket S L y d true false && transferBucket S L y d true true

theorem transfer_cases {S : Nat} {L : Lanes} {y : Int} {d : Direction}
    (h : transfer S L y d = true) (u v : Bool) : transferBucket S L y d u v = true := by
  simp only [transfer,Bool.and_eq_true] at h
  cases u <;> cases v
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem transfer_sound {S a : Nat} {L : Lanes} {y : Int} {d : Direction}
    (h : transfer S L y d = true) (hA : S.testBit a = true) (ha : a < 8192)
    (hy : 0 ≤ y ∧ y ≤ 12)
    (hv : 0 ≤ y + dy (turn (a.testBit y.toNat) d) ∧ y + dy (turn (a.testBit y.toNat) d) ≤ 12)
    (hz : 0 ≤ (pairStep a y d).2.1 ∧ (pairStep a y d).2.1 ≤ 12) :
    let r := pairStep a y d
    r.1 < 8192 ∧ (L.target r.2.2 r.2.1).testBit r.1 = true := by
  let i := y.toNat
  let u := a.testBit i
  let j := y + dy (turn u d)
  let v := a.testBit j.toNat
  let e := turn v (turn u d)
  change 0 ≤ j ∧ j ≤ 12 at hv
  change 0 ≤ j + dy e ∧ j + dy e ≤ 12 at hz
  have hij : i ≠ j.toNat := by
    have hh : dy (turn u d) = -1 ∨ dy (turn u d) = 1 := by cases turn u d <;> simp [dy]
    have : j = y + dy (turn u d) := rfl
    dsimp only [i]
    omega
  have htest := transfer_cases h u v
  change (if j < 0 ∨ 12 < j ∨ j + dy e < 0 ∨ 12 < j + dy e then true
    else bucket S (L.target e (j+dy e)) i j.toNat u v) = true at htest
  rw [ite_eq_right (by omega)] at htest
  constructor
  · have hi : i < 13 := by dsimp [i]; omega
    have hj : j.toNat < 13 := by omega
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n := 13) ha (Nat.pow_lt_pow_right (by decide) hi))
      (Nat.pow_lt_pow_right (by decide) hj)
  · exact bucket_sound htest hij ha hA rfl rfl


/-- Prioritize later columns, then greater heights.  Odd heights prefer
white and even heights black.  The rank is used only on validated data. -/
def digitRank (a : Nat) : Nat := a ^^^ 2730
def tailRank (z : Nat) : Nat := z ^^^ 0x1554aaa5552aa9554aaa5552aa9554aaa
def boardRank (b : Nat) : Nat := 8192 * tailRank (b >>> 13) + digitRank (b % 8192)

theorem digitRank_bound {a : Nat} (ha : a < 8192) : digitRank a < 8192 :=
  Nat.xor_lt_two_pow (n:=13) ha (by decide : 2730 < 2^13)

theorem boardRank_step {a b : Nat} (h : tailRank (a >>> 13) < tailRank (b >>> 13)) :
    boardRank a < boardRank b := by
  have hd := digitRank_bound (Nat.mod_lt a (by decide : 0<8192))
  unfold boardRank
  omega

private def gain (i : Nat) (u : Bool) : Int :=
  if u ^^ (2730:Nat).testBit i then -(2^i : Nat) else (2^i : Nat)

private theorem gain_flip {a i : Nat} {u : Bool} (hu : a.testBit i = u) :
    (digitRank (a ^^^ 2^i) : Int) = digitRank a + gain i u := by
  have he : digitRank (a ^^^ 2^i) = digitRank a ^^^ 2^i := by
    unfold digitRank
    rw [Nat.xor_assoc,Nat.xor_comm (2^i) 2730,←Nat.xor_assoc]
  have ht : (digitRank a).testBit i = (u ^^ (2730:Nat).testBit i) := by
    rw [digitRank,Nat.testBit_xor,hu]
  have h := WidthTen.single_xor i (digitRank a)
  rw [ht,←he] at h
  unfold gain
  split at h <;> simp_all only [ite_true,ite_false,Bool.false_eq_true] <;> omega

private def positive (y : Int) (u v : Bool) : Bool :=
  let j := y + dy (turn u .east)
  decide (turn v (turn u .east) = .west → 0 ≤ j → j ≤ 12 →
    0 < gain y.toNat u + gain j.toNat v)

private theorem all_positive : ports.all
    (fun y => positive y false false && positive y false true &&
      positive y true false && positive y true true) = true := by decide +kernel

theorem bounce_rank {y : Int} {a : Nat} (hy : y ∈ ports)
    (hv : 0 ≤ y + dy (turn (a.testBit y.toNat) .east) ∧
      y + dy (turn (a.testBit y.toNat) .east) ≤ 12)
    (hw : (pairStep a y .east).2.2 = .west) :
    digitRank a < digitRank (pairStep a y .east).1 := by
  let i := y.toNat
  let u := a.testBit i
  let j := y + dy (turn u .east)
  let v := a.testBit j.toNat
  have hp (b c : Bool) : positive y b c = true := by
    have h := List.all_eq_true.mp all_positive y hy
    simp only [Bool.and_eq_true] at h
    cases b <;> cases c
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hg : 0 < gain i u + gain j.toNat v :=
    of_decide_eq_true (hp u v) hw hv.1 hv.2
  have hij : i ≠ j.toNat := by
    have hh : dy (turn u .east) = -1 ∨ dy (turn u .east) = 1 := by cases u <;> decide
    change 0 ≤ j ∧ j ≤ 12 at hv
    have : j=y+dy (turn u .east) := rfl
    have hy' : 0 ≤ y := by simp [ports] at hy;omega
    dsimp only [i]
    omega
  have hv' : (a ^^^ 2^i).testBit j.toNat = v := by
    simp [v,Nat.testBit_two_pow_of_ne hij]
  have h₁ := gain_flip (show a.testBit i = u from rfl)
  have h₂ := gain_flip hv'
  change digitRank a < digitRank (a ^^^ 2^i ^^^ 2^j.toNat)
  omega

@[simp] theorem suffix_lead {a : Nat} (z : Nat) (ha : a < 8192) :
    (2^13*z+a) >>> 13 = z := by
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_add_div (by decide : 0<2^13),Nat.div_eq_of_lt ha]
  rfl

@[simp] theorem low_lead {a : Nat} (z : Nat) (ha : a < 8192) :
    (2^13*z+a) % 8192 = a := by
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]

theorem boardRank_bounce {a a' : Nat} (z : Nat) (ha : a < 8192) (ha' : a' < 8192)
    (h : digitRank a < digitRank a') :
    boardRank (2^13*z+a) < boardRank (2^13*z+a') := by
  simp only [boardRank,suffix_lead z ha,suffix_lead z ha',low_lead z ha,low_lead z ha']
  omega

#print axioms transfer_sound
#print axioms boardRank_step
#print axioms bounce_rank
end LangtonsAnt.Twelve


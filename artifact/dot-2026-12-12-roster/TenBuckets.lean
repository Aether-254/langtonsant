import TenBits
import TenPair
import TenClosure

/-! Two ant steps at the current column, simultaneously over a 2048-bit
subset.  Exit masks are grouped by west renewal or next east launch. -/
namespace LangtonsAnt.WidthTen

structure Lanes where
  w : Nat
  e2 : Nat
  e4 : Nat
  e6 : Nat
  e8 : Nat
  e10 : Nat
  deriving Repr, Inhabited

def Lanes.east (L : Lanes) (y : Int) : Nat :=
  if y = 2 then L.e2 else if y = 4 then L.e4 else if y = 6 then L.e6
  else if y = 8 then L.e8 else if y = 10 then L.e10 else 0

def Lanes.target (L : Lanes) (d : Direction) (y : Int) : Nat :=
  if d = .east then L.east y else L.w

theorem Lanes.east_mem {L : Lanes} {y : Int} {a : Nat} (h : (L.east y).testBit a = true) :
    y ∈ launches := by
  simp only [launches,List.mem_cons,List.not_mem_nil,or_false]
  unfold east at h
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | skip
  split at h <;> first | omega | simp at h

def transferBucket (S : Nat) (L : Lanes) (y : Int) (d : Direction) (u v : Bool) : Bool :=
  let j := y + dy (turn u d)
  let e := turn v (turn u d)
  let z := j + dy e
  if j < 0 ∨ 10 < j ∨ z < 0 ∨ 10 < z then true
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
    (h : transfer S L y d = true) (hA : S.testBit a = true) (ha : a < 2048)
    (hy : 0 ≤ y ∧ y ≤ 10)
    (hv : 0 ≤ y + dy (turn (a.testBit y.toNat) d) ∧ y + dy (turn (a.testBit y.toNat) d) ≤ 10)
    (hz : 0 ≤ (pairStep a y d).2.1 ∧ (pairStep a y d).2.1 ≤ 10) :
    let r := pairStep a y d
    r.1 < 2048 ∧ (L.target r.2.2 r.2.1).testBit r.1 = true := by
  let i := y.toNat
  let u := a.testBit i
  let j := y + dy (turn u d)
  let v := a.testBit j.toNat
  let e := turn v (turn u d)
  change 0 ≤ j ∧ j ≤ 10 at hv
  change 0 ≤ j + dy e ∧ j + dy e ≤ 10 at hz
  have hij : i ≠ j.toNat := by
    have hh : dy (turn u d) = -1 ∨ dy (turn u d) = 1 := by cases turn u d <;> simp [dy]
    have : j = y + dy (turn u d) := rfl
    dsimp only [i]
    omega
  have htest := transfer_cases h u v
  change (if j < 0 ∨ 10 < j ∨ j + dy e < 0 ∨ 10 < j + dy e then true
    else bucket S (L.target e (j+dy e)) i j.toNat u v) = true at htest
  rw [ite_eq_right (by omega)] at htest
  constructor
  · have hi : i < 11 := by dsimp [i]; omega
    have hj : j.toNat < 11 := by omega
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n := 11) ha (Nat.pow_lt_pow_right (by decide) hi))
      (Nat.pow_lt_pow_right (by decide) hj)
  · exact bucket_sound htest hij ha hA rfl rfl

#print axioms transfer_sound
end LangtonsAnt.WidthTen

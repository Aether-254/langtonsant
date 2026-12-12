import TwelveEnergyVector

/-!
# Scalar obligations entailed by the bit-vector checks

Each actual leading-column bit is propagated into the appropriate
western class or active eastern lane. All hints, including a claimed
gate exclusion, are checked against the designated row and the replay.
-/
namespace LangtonsAnt.Twelve.Energy
open WidthTen (pairStep dy)
theorem transfer_cases {S : Nat} {L : Item} {y : Int} {d : Direction}
    (h : transfer S L y d = true) (u v : Bool) : transferBucket S L y d u v = true := by
  simp only [transfer,Bool.and_eq_true] at h
  cases u <;> cases v
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem transfer_sound {S a : Nat} {L : Item} {y : Int} {d : Direction}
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




theorem leftCheck_sound {r : Item} {a : Nat} {k : Kind} {e : Int}
    (hc : leftCheck r = true) (ha : a < 8192)
    (hbit : (r.west k).testBit a = true) (he : e ∈ ports)
    (hg : licensed k (2^13*r.z+a) e.toNat = true) :
    ∃ S, S.testBit a = true ∧ transfer S r e .east = true := by
  have hn : r.low ||| r.mid ||| r.top ||| r.l.w ≠ 0 := by
    intro hz
    have hx := congrArg (fun m => Nat.testBit m a) hz
    cases k <;> simp only [Item.west] at hbit <;> simp [hbit] at hx
  have hp : r.west k ≠ 0 := by intro h;simp [h] at hbit
  have hw : (candidates (r.west k) k (tailSig r.z) e.toNat).testBit a = true := by
    rw [candidates,ite_eq_right hp,Nat.testBit_and,hbit,vector_exact k ha,hg]
    rfl
  let S := inputs r (tailSig r.z) e.toNat
  have hs : S.testBit a = true := by
    cases k <;> simp only [Item.west] at hw <;> simp [S,inputs,hw]
  have hS : S ≠ 0 := by intro h;simp [h] at hs
  simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,hn,false_or] at hc
  refine ⟨S,hs,?_⟩
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc e he)).resolve_left
    (fun h => hS (beq_iff_eq.mp h))

def Fits (r : Item) (k : Kind) (b : Nat) : Prop :=
  b >>> 13 = r.z ∧ (r.west k).testBit (b % 8192) = true

theorem rightCheck_valid {r t : Item} {a k d : Nat} {e : Int}
    (hc : rightCheck k r t e d = true) (he : (r.l.east e).testBit a = true)
    (hg : gate r.z e.toNat = true) :
    launch r.q k r.z e ≠ .timeout ∧ ∀ u y, launch r.q k r.z e = .west u y →
      t.q + d ≤ r.q ∧
        ((d = 0 ∧ u = t.z ∧ transfer (r.l.east e) t y .west = true) ∨
         (0 < d ∧ Fits t (dropped d y) (u >>> (13*(d-1))))) := by
  have hn : r.l.east e ≠ 0 := by intro h; simp [h] at he
  simp only [rightCheck,hn,↓reduceIte] at hc
  by_cases hd : d=15
  · simp [hd,hg] at hc
  rw [ite_eq_right hd] at hc
  constructor
  · intro h;rw [h] at hc;contradiction
  intro u y h
  rw [h] at hc
  obtain ⟨hq,hs⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨of_decide_eq_true hq,?_⟩
  by_cases h₀ : d = 0
  · left
    exact ⟨h₀,by simpa only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq] using hs⟩
  · right
    exact ⟨by omega,by simpa only [h₀,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Fits] using hs⟩

abbrev Hints := Nat → Int → Nat

def Rated (n k : Nat) (rows : Nat → Item) (target : Hints) : Prop :=
  Span (rowCheck k n rows target) 0 n

theorem Rated.row {n k i : Nat} {rows : Nat → Item} {target : Hints}
    (h : Rated n k rows target) (hi : i<n) :
    (0 < (rows i).q ∧ leftCheck (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        rightCheck k (rows i) (rows (target i e / 16)) e (target i e % 16) = true := by
  simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h i (Nat.zero_le _) hi

#print axioms leftCheck_sound
#print axioms rightCheck_valid

end LangtonsAnt.Twelve.Energy


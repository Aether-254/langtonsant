import DuetPair
import DuetGate
import ExposedGrammar

/-!
# Vector checker for a two-column physical frontier

The row index b is the mask at X. Within the row, bit a represents the
mask at X−1, both with stride 15. Lanes 0,1,2 are exterior checkpoints
after west returns to X−2, grouped by height (0,2,higher). Lanes 3..10
are incoming west heads at X−1 after an actual pair at X.

The initial east entry at X−1 is unrestricted except for even height in
[2,14]. After that, the exact western-episode gate is necessary. Each pair
at X−1 either exits west or calls the unique pair at X. Going beyond
X or outside the band ends this bounded-frontier obligation.
-/
namespace LangtonsAnt.ExposedColumn.Duet
open WidthTen (dy pairStep pull pull_test stripes stripes_test)
open Twelve.Energy (arrival Kind)

def ports : List Int := [2,4,6,8,10,12,14]

def guardBits (i : Nat) (u : Bool) : Nat :=
  if u then stripes 15 i else (2^32768-1) ^^^ stripes 15 i

theorem guardBits_test {i a : Nat} {u : Bool} (ha : a < 32768) (hu : a.testBit i = u) :
    (guardBits i u).testBit a = true := by
  cases u <;> simp only [guardBits,ite_true, Bool.false_eq_true, ite_false,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true ha,stripes_test 15 i a ha,hu] <;> rfl

def bucket (S T i j : Nat) (u v : Bool) : Bool :=
  let M := S &&& guardBits i u &&& guardBits j v
  M &&& pull i u (pull j v T) == M

theorem bucket_sound {S T i j a : Nat} {u v : Bool} (hc : bucket S T i j u v = true)
    (hij : i ≠ j) (ha : a < 32768) (hS : S.testBit a = true)
    (hu : a.testBit i = u) (hv : a.testBit j = v) :
    T.testBit (a ^^^ 2^i ^^^ 2^j) = true := by
  have h' := congrArg (fun m => Nat.testBit m a) (beq_iff_eq.mp hc)
  have hv' : (a ^^^ 2^i).testBit j = v := by simp [hv,Nat.testBit_two_pow_of_ne hij]
  simpa only [Nat.testBit_and, hS, guardBits_test ha hu, guardBits_test ha hv, Bool.true_and,
    pull_test hu, pull_test hv'] using h'


structure Table where
  live : Nat
  row : Nat → Nat → Nat

def tag : Kind → Nat
  | .low => 0
  | .mid => 1
  | _ => 2

def head (y : Int) : Nat := 3+y.toNat/2

structure View where
  T : Table
  b : Nat

def enabled (L : View) (k : Kind) (h : Nat) : Nat :=
  L.T.row L.b (tag k) &&& legalVector k L.b h

def entrants (L : View) (h : Nat) : Nat :=
  (if L.b = 0 then 1 else 0) ||| enabled L .low h |||
    enabled L .mid h ||| enabled L .top h

def vert (a : Nat) (y : Int) (d : Direction) : Int :=
  y + dy (turn (a.testBit y.toNat) d)

def View.target (L : View) (d : Direction) (y : Int) : Nat :=
  if d = .west then L.T.row L.b (tag (arrival y))
  else
    let v := vert L.b y .east
    let r := pairStep L.b y .east
    if v < 0 ∨ 14 < v ∨ r.2.2 ≠ .west ∨ r.2.1 < 0 ∨ 14 < r.2.1 then
      2^32768-1
    else if L.T.live.testBit r.1 then L.T.row r.1 (head r.2.1)
    else 0

def transferBucket (S : Nat) (L : View) (y : Int) (d : Direction) (u v : Bool) : Bool :=
  let j := y + dy (turn u d)
  let e := turn v (turn u d)
  let z := j + dy e
  if j < 0 ∨ 14 < j ∨ z < 0 ∨ 14 < z then true
  else bucket S (L.target e z) y.toNat j.toNat u v

def transfer (S : Nat) (L : View) (y : Int) (d : Direction) : Bool :=
  transferBucket S L y d false false && transferBucket S L y d false true &&
  transferBucket S L y d true false && transferBucket S L y d true true

theorem transfer_cases {S : Nat} {L : View} {y : Int} {d : Direction}
    (h : transfer S L y d = true) (u v : Bool) : transferBucket S L y d u v = true := by
  simp only [transfer,Bool.and_eq_true] at h
  cases u <;> cases v
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem transfer_sound {S a : Nat} {L : View} {y : Int} {d : Direction}
    (h : transfer S L y d = true) (hA : S.testBit a = true) (ha : a < 32768)
    (hy : 0 ≤ y ∧ y ≤ 14)
    (hv : 0 ≤ y + dy (turn (a.testBit y.toNat) d) ∧ y + dy (turn (a.testBit y.toNat) d) ≤ 14)
    (hz : 0 ≤ (pairStep a y d).2.1 ∧ (pairStep a y d).2.1 ≤ 14) :
    let r := pairStep a y d
    r.1 < 32768 ∧ (L.target r.2.2 r.2.1).testBit r.1 = true := by
  let i := y.toNat
  let u := a.testBit i
  let j := y + dy (turn u d)
  let v := a.testBit j.toNat
  let e := turn v (turn u d)
  change 0 ≤ j ∧ j ≤ 14 at hv
  change 0 ≤ j + dy e ∧ j + dy e ≤ 14 at hz
  have hij : i ≠ j.toNat := by
    have hh : dy (turn u d) = -1 ∨ dy (turn u d) = 1 := by cases turn u d <;> simp [dy]
    have : j = y + dy (turn u d) := rfl
    dsimp only [i]
    omega
  have htest := transfer_cases h u v
  change (if j < 0 ∨ 14 < j ∨ j + dy e < 0 ∨ 14 < j + dy e then true
    else bucket S (L.target e (j+dy e)) i j.toNat u v) = true at htest
  rw [ite_eq_right (by omega)] at htest
  constructor
  · have hi : i < 15 := by dsimp [i]; omega
    have hj : j.toNat < 15 := by omega
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n := 15) ha (Nat.pow_lt_pow_right (by decide) hi))
      (Nat.pow_lt_pow_right (by decide) hj)
  · exact bucket_sound htest hij ha hA rfl rfl



def line (S : Nat) (L : View) (y : Int) (d : Direction) : Bool :=
  S == 0 || transfer S L y d

def check (T : Table) (b : Nat) : Bool :=
  let L := View.mk T b
  (ports.all fun y => line (entrants L y.toNat) L y .east) &&
  ((0::ports).all fun y => line (T.row b (head y)) L y .west)

def Closed (T : Table) : Prop :=
  T.live.testBit 0 = true ∧
  ∀ b, T.live.testBit b = true → check T b = true

theorem line_ok {a S : Nat} {L : View} {y : Int} {d : Direction}
    (h : line S L y d = true) (ha : S.testBit a = true) :
    transfer S L y d = true := by
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · rw [beq_iff_eq.mp hh] at ha; simp at ha
  exact hh

theorem first_ok (e : Nat) (T : Table) :
    (entrants ⟨T,0⟩ e).testBit 0 = true := by simp [entrants]

theorem entry_ok {T : Table} {b a e : Nat} {h : Int}
    (ha : a < 2^15) (hb : b < 2^15)
    (hc : Twelve.Western.canLaunch 14 (2^15*b+a) h e = true)
    (hs : (T.row b (tag (arrival h))).testBit a = true) :
    (entrants ⟨T,b⟩ e).testBit a = true := by
  have hm := legal_test ha hb hc
  have he : (enabled ⟨T,b⟩ (arrival h) e).testBit a = true := by
    simp [enabled,hs,hm]
  unfold arrival at he
  simp only [entrants,Nat.testBit_or,Bool.or_eq_true]
  split at he
  · exact .inl (.inl (.inr he))
  split at he
  · exact .inl (.inr he)
  exact .inr he

#print axioms transfer_sound
#print axioms entry_ok
end LangtonsAnt.ExposedColumn.Duet


import TriGate

/-!
# Vector-verified three-column control with checked projections

Each key fixes the second and third columns. A lane is a bitset of
possible first columns. The narrower mode has only two columns, and
the third mask is zero. Projection is allowed at an actual return from
the middle column, never by dropping an arbitrary history.
-/
namespace LangtonsAnt.ExposedColumn.Trio
open WidthTen (dy pairStep)
open Twelve.Energy (arrival Kind)
open Duet (tag head ports bucket bucket_sound vert)

structure Key where
  wide : Bool
  mid : Nat
  tip : Nat
  deriving DecidableEq

def Key.last (k : Key) := if k.wide then k.tip else k.mid

def Key.order (k : Key) := (if k.wide then 2^30 else 0) + join k.mid k.tip

structure Table where
  permit : Nat
  count : Nat
  locate : Key → Nat
  select : Nat → Key
  data : Key → Nat → Nat

def Table.valid (T : Table) (k : Key) : Bool :=
  let i := T.locate k
  decide (i < T.count ∧ T.select i = k)

def Table.lane (T : Table) (k : Key) (z : Nat) : Nat :=
  if T.valid k then T.data k z else 0

theorem Table.valid_of_lane {T : Table} {k : Key} {a z : Nat}
    (h : (T.lane k z).testBit a = true) : T.valid k = true := by
  unfold lane at h
  split at h
  next ok => exact ok
  next => simp at h

def port (far : Bool) (d : Direction) (y : Int) :=
  (if far then 27 else if d=.west then 19 else 11)+y.toNat/2

structure View where
  T : Table
  k : Key

def enabled (L : View) (j : Kind) (e : Nat) : Nat :=
  let S := L.T.lane L.k (tag j)
  if S = 0 then 0 else S &&& permission j L.k.mid L.k.tip e

def entrants (L : View) (e : Nat) : Nat :=
  (if L.k = ⟨true,0,0⟩ ∧ 6 ≤ e then 1 else 0) ||| enabled L .low e |||
    enabled L .mid e ||| enabled L .top e

def View.target (L : View) (d : Direction) (y : Int) : Nat :=
  if d = .west then L.T.lane L.k (tag (arrival y))
  else L.T.lane L.k (port false .east y)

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

theorem line_ok {a S : Nat} {L : View} {y : Int} {d : Direction}
    (h : line S L y d = true) (ha : S.testBit a = true) :
    transfer S L y d = true := by
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · rw [beq_iff_eq.mp hh] at ha; simp at ha
  exact hh

theorem first_ok {e : Nat} (T : Table) (he : 6 ≤ e) :
    (entrants ⟨T,⟨true,0,0⟩⟩ e).testBit 0 = true := by simp [entrants,he]

theorem entry_ok {T : Table} {k : Key} {a e : Nat} {h : Int}
    (ha : a < 2^15) (hb : k.mid < 2^15) (hc : k.tip < 2^15)
    (hl : Twelve.Western.canLaunch 14 (join a (join k.mid k.tip)) h e = true)
    (hs : (T.lane k (tag (arrival h))).testBit a = true) :
    (entrants ⟨T,k⟩ e).testBit a = true := by
  have hm := permission_test ha hb hc hl
  have hn : T.lane k (tag (arrival h)) ≠ 0 := by intro ht;rw [ht] at hs;simp at hs
  have he : (enabled ⟨T,k⟩ (arrival h) e).testBit a = true := by
    simp [enabled,hn,hs,hm]
  unfold arrival at he
  simp only [entrants,Nat.testBit_or,Bool.or_eq_true]
  split at he
  · exact .inl (.inl (.inr he))
  split at he
  · exact .inl (.inr he)
  exact .inr he

def Key.read (k : Key) (far : Bool) := if far then k.tip else k.mid
def Key.write (k : Key) (far : Bool) (v : Nat) : Key :=
  if far then {k with tip := v} else {k with mid := v}

/-- A west departure at the middle column may drop the old first
column, but only when this exact mask and exit height are accepted by
the corresponding narrower exterior lane. -/
def project (T : Table) (k : Key) (y : Int) : Bool :=
  k.wide && (T.lane ⟨false,k.tip,0⟩ (tag (arrival y))).testBit k.mid

def downstream (T : Table) (k : Key) (far : Bool) (d : Direction) (y : Int) : Nat :=
  if d = .west then
    if far then T.lane k (port false .west y)
    else if project T k y then 2^32768-1 else T.lane k (head y)
  else if far || !k.wide then 2^32768-1 else T.lane k (port true .east y)

def follow (T : Table) (k : Key) (far : Bool) (d : Direction) (y : Int) : Nat :=
  let m := k.read far
  let j := vert m y d
  let r := pairStep m y d
  if j < 0 ∨ 14 < j ∨ r.2.1 < 0 ∨ 14 < r.2.1 then 2^32768-1
  else downstream T (k.write far r.1) far r.2.2 r.2.1

def held (T : Table) (k : Key) (far : Bool) (d : Direction) (y : Int) : Bool :=
  let S := T.lane k (port far d y)
  S == 0 || S &&& follow T k far d y == S

def check (T : Table) (k : Key) : Bool :=
  T.permit.testBit k.last &&
  ((ports.all fun y => line (entrants ⟨T,k⟩ y.toNat) ⟨T,k⟩ y .east) &&
  (((0::ports).all fun y => line (T.lane k (head y)) ⟨T,k⟩ y .west) &&
  (((0::ports).all fun y => held T k false .east y) &&
  (((0::ports).all fun y => held T k false .west y) &&
  ((0::ports).all fun y => held T k true .east y)))))

def Closed (T : Table) : Prop :=
  T.valid ⟨true,0,0⟩ = true ∧ ∀ k, T.valid k = true → check T k = true

theorem verified {T : Table} (hv : T.valid ⟨true,0,0⟩ = true)
    (h : ∀ i, i<T.count → check T (T.select i) = true) : Closed T := by
  refine ⟨hv,?_⟩
  intro k hk
  simp only [Table.valid,decide_eq_true_eq] at hk
  exact hk.2 ▸ h _ hk.1

theorem held_ok {T : Table} {k : Key} {far : Bool} {d : Direction} {y : Int} {a : Nat}
    (hh : held T k far d y = true)
    (hs : (T.lane k (port far d y)).testBit a = true)
    (hv : 0 ≤ vert (k.read far) y d ∧ vert (k.read far) y d ≤ 14)
    (hy : 0 ≤ (pairStep (k.read far) y d).2.1 ∧ (pairStep (k.read far) y d).2.1 ≤ 14) :
    let r := pairStep (k.read far) y d
    (downstream T (k.write far r.1) far r.2.2 r.2.1).testBit a = true := by
  rcases Bool.or_eq_true_iff.mp hh with h|h
  · rw [beq_iff_eq.mp h] at hs;simp at hs
  have h₀ := congrArg (fun z => Nat.testBit z a) (beq_iff_eq.mp h)
  rw [Nat.testBit_and,hs,Bool.true_and] at h₀
  unfold follow at h₀
  dsimp only at h₀
  rw [ite_eq_right (by omega)] at h₀
  exact h₀

#print axioms entry_ok
#print axioms transfer_sound
#print axioms verified
#print axioms held_ok
end LangtonsAnt.ExposedColumn.Trio

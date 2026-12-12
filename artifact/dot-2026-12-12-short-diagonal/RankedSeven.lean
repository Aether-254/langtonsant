import RankedPartition

/-!
# Seven-cut tests for a shorter diagonal period

The tests inspect two prefixes, never the central interface.
For a true top scan the first seven cuts cost at least 24 and, if
they cost at most 27, at least 12 of those units are on odd cuts.
For a bottom scan replace 24/27/12/odd by 23/26/13/even.
A prefix that violates either inequality must fit the following
union of two remaining budgets at every step.
-/

namespace LangtonsAnt.RankPorts.Seven
open Packed

def low (s : Bool) := if s then 23 else 22
def high (s : Bool) := if s then 27 else 26
def weak (s : Bool) := if s then 11 else 12

/-- The constrained parity is odd from the top and even from the bottom. -/
def cap (s : Bool) (c : Cursor) : Nat :=
  let spent := c.even + c.oddCost
  let after := 6-c.depth
  let used := if s then c.oddCost else c.even
  let rest := weak s - used
  let account := high s - spent - after
  let alt := if odd c.depth == s then min account (rest - after/2)
    else if used + (after+1)/2 ≤ weak s then account else 0
  max (low s - spent - after) alt

def left (s : Bool) (c : Cursor) := choose c.front (odd c.depth) (cap s c) false
def right (s : Bool) (c : Cursor) := choose c.front (odd c.depth) (cap s c) true

def options (s : Bool) (c : Cursor) : Branches :=
  let rs := right s c
  (left s c).flatMap fun a =>
    rs.filterMap fun b =>
      let j := c.charge a.length b.length
      if 0 < j && j ≤ cap s c then some (a,b) else none

def next (s : Bool) (c : Cursor) (z : Lane × Lane) (m : Table) : Cursor :=
  let j := c.charge z.1.length z.2.length
  ⟨project s (odd c.depth) (two z.1 z.2) m, c.depth+1, c.e j, c.o j⟩

def test (s : Bool) (k : Cursor → Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  let m := close (raw (two z.1 z.2))
  if consistent m then k (next s c z m) else true

def verify (s : Bool) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1, c => (options s c).all (test s (verify s n) c)

theorem node {s : Bool} {n : Nat} {c : Cursor}
    (h : (options s c).all (test s (verify s n) c) = true) :
    verify s (n+1) c = true := h

def only (s : Bool) (c : Cursor) (xs : Branches) : Cursor :=
  let z := pick xs 0 ([],[])
  next s c z (close (raw (two z.1 z.2)))

theorem descend {s : Bool} {n : Nat} {c : Cursor} {xs : Branches}
    (h : xs.length = 1) (hx : verify s n (only s c xs) = true) :
    xs.all (test s (verify s n) c) = true := by
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp h
  rw [List.all_cons, List.all_nil, Bool.and_true, test]
  split
  · exact hx
  · rfl

theorem follow {s : Bool} {n : Nat} {c : Cursor} {a b : Lane}
    (h : verify s (n+1) c = true) (ha : a ∈ left s c) (hb : b ∈ right s c)
    (hj : 0 < c.charge a.length b.length) (hc : c.charge a.length b.length ≤ cap s c)
    (hm : consistent (close (raw (two a b))) = true) :
    verify s n (next s c (a,b) (close (raw (two a b)))) = true := by
  have he : (a,b) ∈ options s c := by
    apply List.mem_flatMap.mpr
    refine ⟨a, ha, ?_⟩
    exact List.mem_filterMap.mpr ⟨b, hb, by simp [hj, hc]⟩
  rw [verify, List.all_eq_true] at h
  have ht := h (a,b) he
  simpa only [test, hm, ↓reduceIte] using ht

end LangtonsAnt.RankPorts.Seven

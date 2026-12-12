import RankedExplore

/-!
# Partitioning kernel work

The partition points are arbitrary. The following lemmas allow a
computed Boolean conjunction to be checked by any binary tree of
sub-conjunctions; no generated list of answers is trusted.
-/

namespace LangtonsAnt.RankPorts
open Packed
abbrev Branches := List (Lane × Lane)

theorem divide {xs : Branches} {f : Lane × Lane → Bool} (k : Nat)
    (hl : (xs.take k).all f = true) (hr : (xs.drop k).all f = true) :
    xs.all f = true := by
  simpa only [List.take_append_drop] using
    (show (xs.take k ++ xs.drop k).all f = true by rw [List.all_append, hl, hr]; rfl)

theorem node {q : Scan} {n : Nat} {c : Cursor}
    (h : (q.options c).all (q.check (q.verify n) c) = true) :
    q.verify (n+1) c = true := h

def onlyNext (q : Scan) (c : Cursor) (xs : Branches) : Cursor :=
  let z := pick xs 0 ([],[])
  q.advance c z (close (raw (two z.1 z.2)))

def singleOK (q : Scan) (c : Cursor) (xs : Branches) : Bool :=
  let b := onlyNext q c xs
  xs.length == 1 && (!q.cheap || marked q.atlas q.side b.depth b.even b.oddCost (shape b.front))

theorem descend {q : Scan} {n : Nat} {c : Cursor} {xs : Branches}
    (h : singleOK q c xs = true)
    (hx : q.verify n (onlyNext q c xs) = true) :
    xs.all (q.check (q.verify n) c) = true := by
  obtain ⟨hlen, hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq hlen)
  rw [List.all_cons, List.all_nil, Bool.and_true, Scan.check]
  dsimp only
  split
  · exact Bool.and_eq_true_iff.mpr ⟨hg, hx⟩
  · rfl

end LangtonsAnt.RankPorts

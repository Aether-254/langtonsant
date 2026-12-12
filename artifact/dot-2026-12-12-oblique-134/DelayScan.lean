import DelayFrontier
import DelayGuard

/-!
# One-ended delayed port search

A query chooses an orientation, a wall, a clock horizon, and a
lookahead depth. No period-specific arithmetic is hidden in the
scanner. Reaching the requested depth, even on an empty terminal
frontier, would make the checker fail.
-/
namespace LangtonsAnt.RankPorts.Delay
open Packed

structure Query where
  H : Nat
  s : Bool
  q : Bool
  look : Nat

structure Cursor where
  d : Nat
  m : Nat
  u : Buffer Slot

def start (m : Nat) : Cursor := ⟨0,m,empty⟩

def Cursor.cap (c : Cursor) (n : Nat) :=
  (c.u.long.length - c.u.short.length) + (c.m - Window.floorCost n)

def Cursor.amount (c : Cursor) (a : Lane) := a.length - c.u.long.length

def Query.candidates (r : Query) (n : Nat) (c : Cursor) :=
  let h := Window.horiz r.q c.d
  lanes (odd c.d) (c.u.incoming h) (c.u.outgoing h) (c.cap n)

def Query.allow (r : Query) (n : Nat) (c : Cursor) (a : Lane) : Bool :=
  let z := c.amount a
  z ≤ c.m && c.u.one.length + z > 0 &&
    feasible r.look (odd (c.d+1)) n (c.m-z) c.u.one.length c.u.two.length z

def Query.options (r : Query) (n : Nat) (c : Cursor) :=
  (r.candidates n c).filter (r.allow n c)

def pack (c : Cursor) (a : Lane) := pair a (singleton c.u)

def matrix (c : Cursor) (a : Lane) := Bulk.close (raw (pack c a))

def Query.next (r : Query) (c : Cursor) (a : Lane) (m : Table) : Cursor :=
  ⟨c.d+1,c.m - c.amount a,advance r.H r.s (Window.horiz r.q c.d) (pack c a) m⟩

def Query.check (r : Query) (go : Cursor → Bool) (c : Cursor) (a : Lane) :=
  let m := matrix c a
  if consistent m then go (r.next c a m) else true

def Query.verify (r : Query) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1, c => (r.options n c).all (r.check (r.verify n) c)

theorem Query.take {r : Query} {n : Nat} {c : Cursor} {a : Lane}
    (h : r.verify (n+1) c = true)
    (ha : a ∈ r.candidates n c) (hc : r.allow n c a = true)
    (hm : consistent (matrix c a) = true) :
    r.verify n (r.next c a (matrix c a)) = true := by
  rw [verify,List.all_eq_true] at h
  have he := h a (List.mem_filter.mpr ⟨ha,hc⟩)
  simpa only [check,hm,↓reduceIte] using he

theorem divide {xs : List Lane} {f : Lane → Bool} (k : Nat)
    (hl : (xs.take k).all f = true) (hr : (xs.drop k).all f = true) :
    xs.all f = true := by
  simpa only [List.take_append_drop] using
    (show (xs.take k ++ xs.drop k).all f = true by rw [List.all_append,hl,hr]; rfl)

theorem node {r : Query} {n : Nat} {c : Cursor}
    (h : (r.options n c).all (r.check (r.verify n) c) = true) :
    r.verify (n+1) c = true := h

def onlyNext (r : Query) (c : Cursor) (xs : List Lane) : Cursor :=
  let a := xs.headD []
  r.next c a (matrix c a)

theorem descend {r : Query} {n : Nat} {c : Cursor} {xs : List Lane}
    (h : xs.length = 1)
    (hx : r.verify n (onlyNext r c xs) = true) :
    xs.all (r.check (r.verify n) c) = true := by
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
  rw [List.all_cons,List.all_nil,Bool.and_true,Query.check]
  split
  · exact hx
  · rfl

end LangtonsAnt.RankPorts.Delay

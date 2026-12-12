import RankedShape

/-!
# Bounded two-ended search

The cheap scan covers every prefix of cost at most 21, proving a
depth bound and a finite atlas of possible signatures. In the long
scan suppose the span were at least 14. The first seven cuts at one of
the two ends must cost at most 25 (top) or 26 (bottom). Reserve a
crossing on every remaining required cut and check every ordered
merge allowed by the port constraints. On reaching a cheap suffix
the atlas is a necessary condition, not an existence oracle.
-/

namespace LangtonsAnt.RankPorts
open Packed

def threshold (s : Bool) := if s then 25 else 26

structure Scan where
  atlas : Atlas
  side : Bool
  cheap : Bool

structure Cursor where
  front : Frontier
  depth : Nat
  even : Nat
  oddCost : Nat

def start : Cursor := ⟨empty,0,0,0⟩

def Scan.cap (q : Scan) (c : Cursor) : Nat :=
  let spent := c.even + c.oddCost
  if q.cheap then 21 - spent else
    let d := c.depth
    let rem := 13-d
    let account := if odd d then budget q.side true - c.oddCost
      else budget q.side false - c.even
    let maxJ := min (52 - spent - rem) (account - rem/2)
    if d < 7 then min maxJ (threshold q.side - spent - (6-d)) else maxJ

def Scan.left (q : Scan) (c : Cursor) := choose c.front (odd c.depth) (q.cap c) false
def Scan.right (q : Scan) (c : Cursor) := choose c.front (odd c.depth) (q.cap c) true

def Cursor.charge (c : Cursor) (x y : Nat) := x + y - flow c.front true

def Cursor.e (c : Cursor) (j : Nat) := c.even + if odd c.depth then 0 else j
def Cursor.o (c : Cursor) (j : Nat) := c.oddCost + if odd c.depth then j else 0

def Scan.allow (q : Scan) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  0 < j && j ≤ q.cap c && (q.cheap ||
    partner q.atlas q.side (c.depth+1)
      (budget q.side false - c.e j) (budget q.side true - c.o j)
      (nextShape c.front x y (odd c.depth)))

abbrev Bucket := Nat × List Lane

def insertLane (n : Nat) (x : Lane) : List Bucket → List Bucket
  | [] => [(n,[x])]
  | (m,ys) :: rest =>
    if n == m then (m,x::ys) :: rest else (m,ys) :: insertLane n x rest

def buckets : List Lane → List Bucket
  | [] => []
  | x::xs => insertLane x.length x (buckets xs)

private theorem bucket_mem {x : Lane} {xs : List Lane} (h : x ∈ xs) :
    ∃ b ∈ buckets xs, b.1 = x.length ∧ x ∈ b.2 := by
  have put (y : Lane) (l : List Bucket) (hh : y = x ∨ ∃ b ∈ l, b.1 = x.length ∧ x ∈ b.2) :
      ∃ b ∈ insertLane y.length y l, b.1 = x.length ∧ x ∈ b.2 := by
    induction l with
    | nil =>
      simp at hh
      subst y
      simp [insertLane]
    | cons b bs ih =>
      obtain ⟨m,ys⟩ := b
      rw [insertLane]
      by_cases h₁ : y.length = m
      · simp only [h₁, beq_self_eq_true, ↓reduceIte]
        rcases hh with rfl|⟨b,hb,he,hx⟩
        · exact ⟨_, List.mem_cons_self, h₁.symm, List.mem_cons_self⟩
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact ⟨_, List.mem_cons_self, he, List.mem_cons_of_mem _ hx⟩
          · exact ⟨b, List.mem_cons_of_mem _ hb, he, hx⟩
      · simp only [beq_iff_eq, h₁, ↓reduceIte]
        rcases hh with h|⟨b,hb,he,hx⟩
        · obtain ⟨z,hz,hz'⟩ := ih (.inl h)
          exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact ⟨_, List.mem_cons_self, he, hx⟩
          · obtain ⟨z,hz,hz'⟩ := ih (.inr ⟨b,hb,he,hx⟩)
            exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [buckets]
    apply put
    rcases List.mem_cons.mp h with h|h
    · exact .inl h.symm
    · exact .inr (ih h)

def Scan.options (q : Scan) (c : Cursor) : List (Lane × Lane) :=
  let rs := buckets (q.right c)
  (buckets (q.left c)).flatMap fun a =>
    rs.flatMap fun b =>
      if q.allow c a.1 b.1 then a.2.flatMap (fun x => b.2.map (x, ·)) else []

def Scan.advance (q : Scan) (c : Cursor) (z : Lane × Lane) (m : Table) : Cursor :=
  let j := c.charge z.1.length z.2.length
  ⟨project q.side (odd c.depth) (two z.1 z.2) m, c.depth+1, c.e j, c.o j⟩

def Scan.check (q : Scan) (next : Cursor → Bool) (c : Cursor) (z : Lane × Lane) :=
  let m := close (raw (two z.1 z.2))
  if consistent m then
    let b := q.advance c z m
    (!q.cheap || marked q.atlas q.side b.depth b.even b.oddCost (shape b.front)) && next b
  else true

def Scan.verify (q : Scan) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1, c => (q.options c).all (q.check (q.verify n) c)

def Scan.good (q : Scan) := q.verify (if q.cheap then 7 else 14) start

theorem Scan.accept {q : Scan} {c : Cursor} {fuel : Nat}
    (h : q.verify fuel c = true) : 0 < fuel := by
  cases fuel
  · contradiction
  · omega

theorem Scan.take {q : Scan} {c : Cursor} {n : Nat} {a b : Lane}
    (h : q.verify (n+1) c = true) (ha : a ∈ q.left c) (hb : b ∈ q.right c)
    (hu : q.allow c a.length b.length = true)
    (hm : consistent (close (raw (two a b))) = true) :
    let c' := q.advance c (a,b) (close (raw (two a b)))
    (q.cheap = true → marked q.atlas q.side c'.depth c'.even c'.oddCost (shape c'.front) = true) ∧
      q.verify n c' = true := by
  have he : (a,b) ∈ q.options c := by
    obtain ⟨x,hx,ex,ax⟩ := bucket_mem ha
    obtain ⟨y,hy,ey,by'⟩ := bucket_mem hb
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
    simp only [ex, ey, hu, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩
  rw [verify, List.all_eq_true] at h
  have hc := h (a,b) he
  simp only [check, hm, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  exact ⟨fun hq => hc.1.resolve_left (by simp [hq]), hc.2⟩

end LangtonsAnt.RankPorts

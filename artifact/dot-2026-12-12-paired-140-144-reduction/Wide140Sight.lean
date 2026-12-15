import WideReserve
import BulkCorrect
import RankedPartition
import RankedAtlas

/-!
# A shared search for all periods up to 140

Only a proper prefix is examined; the seam on the opposite wall is
not touched. The opposite prefix can have a smaller true budget than
the displayed 140-tick horizon. The shortfall must be identical in
the even and the odd account.
-/

namespace LangtonsAnt.RankPorts.Wide140Sight
open Packed

def horizon : WideHorizon := ⟨140,by decide,by decide⟩
def account (s p : Bool) := if s == p then 34 else 36
def quota (s : Bool) := if s then 36 else 33

def partner (s : Bool) (d e o : Nat) (x : Shape) : Bool :=
  if 21 < e+o then true else
    if d < 8 then false else
      (List.range (min e o + 1)).any fun δ =>
        (List.range 7).any fun n => 14 ≤ d+n && odd d == odd n &&
          (atlas (!s) n (o-δ) (e-δ)).any (compatible (odd d) x)

structure Query where
  side : Bool
  cheap : Bool

def Query.cap (q : Query) (c : Cursor) : Nat :=
  let spent := c.even + c.oddCost
  if q.cheap then 21 - spent else
    let d := c.depth
    let rem := 13-d
    let allowed := if odd d then account q.side true - c.oddCost
      else account q.side false - c.even
    let maxJ := min (70 - spent - rem) (allowed - rem/2)
    if d < 7 then min maxJ (quota q.side - spent - (6-d)) else maxJ

def Query.left (q : Query) (c : Cursor) := choose c.front (odd c.depth) (q.cap c) false
def Query.right (q : Query) (c : Cursor) := choose c.front (odd c.depth) (q.cap c) true

def Query.allow (q : Query) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  let u := nextShape c.front x y (odd c.depth)
  0 < j && j ≤ q.cap c && (q.cheap ||
    ((c.depth != 0 || x ≤ y) &&
      (7 ≤ c.depth || c.e j + c.o j + Peek.reserve (6-c.depth) (odd (c.depth+1)) u ≤ quota q.side) &&
      partner q.side (c.depth+1)
        (account q.side false - c.e j) (account q.side true - c.o j) u))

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

def Query.options (q : Query) (c : Cursor) : List (Lane × Lane) :=
  let rs := buckets (q.right c)
  (buckets (q.left c)).flatMap fun a =>
    rs.flatMap fun b =>
      if q.allow c a.1 b.1 then a.2.flatMap (fun x => b.2.map (x, ·)) else []

def Query.advance (q : Query) (c : Cursor) (z : Lane × Lane) (m : Table) : Cursor :=
  let j := c.charge z.1.length z.2.length
  ⟨horizon.push q.side (odd c.depth) (two z.1 z.2) m, c.depth+1, c.e j, c.o j⟩

def Query.check (q : Query) (next : Cursor → Bool) (c : Cursor) (z : Lane × Lane) :=
  let m := Bulk.close (raw (two z.1 z.2))
  if consistent m then
    let b := q.advance c z m
    (!q.cheap || marked atlas q.side b.depth b.even b.oddCost (shape b.front)) && next b
  else true

def Query.verify (q : Query) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1, c => (q.options c).all (q.check (q.verify n) c)

theorem Query.accept {q : Query} {c : Cursor} {fuel : Nat}
    (h : q.verify fuel c = true) : 0 < fuel := by
  cases fuel
  · contradiction
  · omega

theorem Query.take {q : Query} {c : Cursor} {n : Nat} {a b : Lane}
    (h : q.verify (n+1) c = true) (ha : a ∈ q.left c) (hb : b ∈ q.right c)
    (hu : q.allow c a.length b.length = true)
    (hm : consistent (Bulk.close (raw (two a b))) = true) :
    let c' := q.advance c (a,b) (Bulk.close (raw (two a b)))
    (q.cheap = true → marked atlas q.side c'.depth c'.even c'.oddCost (shape c'.front) = true) ∧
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

theorem node {q : Query} {n : Nat} {c : Cursor}
    (h : (q.options c).all (q.check (q.verify n) c) = true) :
    q.verify (n+1) c = true := h

def onlyNext (q : Query) (c : Cursor) (xs : Branches) : Cursor :=
  let z := pick xs 0 ([],[])
  q.advance c z (Bulk.close (raw (two z.1 z.2)))

def singleOK (q : Query) (c : Cursor) (xs : Branches) : Bool :=
  let b := onlyNext q c xs
  xs.length == 1 && (!q.cheap || marked atlas q.side b.depth b.even b.oddCost (shape b.front))

theorem descend {q : Query} {n : Nat} {c : Cursor} {xs : Branches}
    (h : singleOK q c xs = true)
    (hx : q.verify n (onlyNext q c xs) = true) :
    xs.all (q.check (q.verify n) c) = true := by
  obtain ⟨hlen, hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq hlen)
  rw [List.all_cons, List.all_nil, Bool.and_true, Query.check]
  dsimp only
  split
  · exact Bool.and_eq_true_iff.mpr ⟨hg, hx⟩
  · rfl

end LangtonsAnt.RankPorts.Wide140Sight

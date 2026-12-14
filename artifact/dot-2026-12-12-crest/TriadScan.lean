import TriadChart
import RankedExplore

/-!
# Two scans for the three-lane diagonal

From the upper wall we prove seven simultaneous lower bounds and a
set of cheap signatures. From the lower wall we use both results to
limit the remaining distance. All arithmetic filters precede the
matrix check. The proof of coverage is independent of chart contents.
-/
namespace LangtonsAnt.RankPorts.Triad
open Packed

structure Cursor where
  f : Frontier
  d : Nat
  e : Nat
  o : Nat

def start : Cursor := ⟨empty,0,0,0⟩

def Cursor.charge (c : Cursor) (x y z : Nat) := x+y+z - flow c.f true

structure Mark where
  e : Nat
  o : Nat
  sig : Shape

def Cursor.mark (c : Cursor) (s : Bool) (x y z : Nat) : Mark :=
  let j := c.charge x y z
  let p := odd c.d
  ⟨c.e + (if p then 0 else j),c.o + (if p then j else 0),nextShape c.f x y z s p⟩

def Mark.total (m : Mark) := m.e+m.o

def Mark.good (m : Mark) (a : Chart) (d : Nat) : Bool :=
  lower d ≤ m.total && allMarked a d m.e m.o m.sig

def Mark.later (m : Mark) (d : Nat) : Bool :=
  d < 7 &&
    (m.total + reserve (7-d) (odd d) m.sig ≤ 35 ||
     m.total + first (odd d) m.sig ≤ target (d+1))

def Mark.bottom (m : Mark) (a : Chart) (d : Nat) : Bool :=
  m.total ≤ limit d &&
    (7 ≤ d || m.total + reserve (7-d) (odd d) m.sig ≤ 31) &&
    (13 ≤ d || m.total + first (odd d) m.sig ≤ limit (d+1)) &&
    (12 ≤ d || m.total + pair (odd d) m.sig ≤ limit (d+2)) &&
    partner a d (35-m.o) (32-m.e) m.sig

structure Query where
  a : Chart
  s : Bool

def Query.cap (q : Query) (c : Cursor) : Nat :=
  let spent := c.e+c.o
  if q.s then 35-spent-(6-c.d) else
    let rem := 12-c.d
    let cash := if odd c.d then 35-c.o else 32-c.e
    let hard := min (67-spent-rem) (cash-rem/2)
    if c.d < 7 then min hard (31-spent-(6-c.d)) else
      min hard (limit (c.d+1) - spent)

def Query.pool (q : Query) (c : Cursor) (r : Rail) :=
  choose c.f (odd c.d) (q.cap c) r

def Query.basic (q : Query) (c : Cursor) (x y z : Nat) : Bool :=
  let j := c.charge x y z
  0 < j && j ≤ q.cap c && (c.d != 0 || x ≤ y && y ≤ z)

def Query.allow (q : Query) (c : Cursor) (x y z : Nat) : Bool :=
  let t := c.mark q.s x y z
  q.basic c x y z &&
    (if q.s then !t.good q.a (c.d+1) || t.later (c.d+1) else t.bottom q.a (c.d+1))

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

abbrev Branch := Lane × Lane × Lane
abbrev Branches := List Branch

def Query.options (q : Query) (c : Cursor) : Branches :=
  let bs := buckets (q.pool c .blue)
  let cs := buckets (q.pool c .gold)
  (buckets (q.pool c .red)).flatMap fun a =>
    bs.flatMap fun b => cs.flatMap fun g =>
      if q.allow c a.1 b.1 g.1 then
        a.2.flatMap (fun x => b.2.flatMap (fun y => g.2.map (x,y,·))) else []

def pack (t : Branch) := three t.1 t.2.1 t.2.2

def matrix (t : Branch) := Bulk.close (raw (pack t))

def Query.advance (q : Query) (c : Cursor) (t : Branch) (m : Table) : Cursor :=
  let u := c.mark q.s t.1.length t.2.1.length t.2.2.length
  ⟨project q.s (odd c.d) (pack t) m, c.d+1, u.e, u.o⟩

def Query.accept (q : Query) (c : Cursor) (t : Branch) :=
  !q.s || (c.mark q.s t.1.length t.2.1.length t.2.2.length).good q.a (c.d+1)

def Query.check (q : Query) (next : Cursor → Bool) (c : Cursor) (t : Branch) :=
  let m := matrix t
  if consistent m then q.accept c t && next (q.advance c t m) else true

def Query.verify (q : Query) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1, c => (q.options c).all (q.check (q.verify n) c)

theorem Query.take {q : Query} {c : Cursor} {n : Nat} {a b g : Lane}
    (h : q.verify (n+1) c = true) (ha : a ∈ q.pool c .red)
    (hb : b ∈ q.pool c .blue) (hg : g ∈ q.pool c .gold)
    (hu : q.allow c a.length b.length g.length = true)
    (hm : consistent (matrix (a,b,g)) = true) :
    (q.s = true → (c.mark q.s a.length b.length g.length).good q.a (c.d+1) = true) ∧
      q.verify n (q.advance c (a,b,g) (matrix (a,b,g))) = true := by
  have he : (a,b,g) ∈ q.options c := by
    obtain ⟨x,hx,ex,ax⟩ := bucket_mem ha
    obtain ⟨y,hy,ey,by'⟩ := bucket_mem hb
    obtain ⟨z,hz,ez,gz⟩ := bucket_mem hg
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩⟩
    simp only [ex, ey, ez, hu, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨a,ax,List.mem_flatMap.mpr ⟨b,by',List.mem_map_of_mem gz⟩⟩
  rw [verify, List.all_eq_true] at h
  have hc := h (a,b,g) he
  simp only [check, hm, ↓reduceIte, Bool.and_eq_true, accept, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  exact ⟨fun hq => hc.1.resolve_left (by simp [hq]), hc.2⟩

theorem divide {xs : Branches} {f : Branch → Bool} (k : Nat)
    (hl : (xs.take k).all f = true) (hr : (xs.drop k).all f = true) :
    xs.all f = true := by
  simpa only [List.take_append_drop] using
    (show (xs.take k ++ xs.drop k).all f = true by rw [List.all_append,hl,hr];rfl)

theorem node {q : Query} {n : Nat} {c : Cursor}
    (h : (q.options c).all (q.check (q.verify n) c) = true) :
    q.verify (n+1) c = true := h

def onlyNext (q : Query) (c : Cursor) (xs : Branches) : Cursor :=
  let z := pick xs 0 ([],[],[])
  q.advance c z (matrix z)

def singleOK (q : Query) (c : Cursor) (xs : Branches) : Bool :=
  xs.length == 1 && q.accept c (pick xs 0 ([],[],[]))

theorem descend {q : Query} {n : Nat} {c : Cursor} {xs : Branches}
    (h : singleOK q c xs = true)
    (hx : q.verify n (onlyNext q c xs) = true) :
    xs.all (q.check (q.verify n) c) = true := by
  obtain ⟨hlen, hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (eq_of_beq hlen)
  rw [List.all_cons, List.all_nil, Bool.and_true, Query.check]
  split
  · exact Bool.and_eq_true_iff.mpr ⟨hg, hx⟩
  · rfl

end LangtonsAnt.RankPorts.Triad

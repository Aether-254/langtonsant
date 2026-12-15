import WideReserve
import BulkCorrect
import RankedPartition
import RankedAtlas
import BulkGuarded
import WidePairGap
import WideVisitToll
import WideTwinBridge
import TwinCuts
import Shared27Data
import WideSeamReserve
import TwinCertified
import SharedAtlas136


/- original section: Wide148Sight.lean -/

/-!
# A shared search for all periods up to 148

Only a proper prefix is examined; the seam on the opposite wall is
not touched. The opposite prefix can have a smaller true budget than
the displayed 148-tick horizon. The shortfall must be identical in
the even and the odd account.
-/

namespace LangtonsAnt.RankPorts.Wide148Sight
open Packed

def horizon : WideHorizon := ⟨148,by decide,by decide⟩
def account (s p : Bool) := if s == p then 36 else 38
def quota (s : Bool) := if s then 38 else 35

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
    let maxJ := min (74 - spent - rem) (allowed - rem/2)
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

end LangtonsAnt.RankPorts.Wide148Sight

/- original section: Wide148Budgets.lean -/

/-!
# Charging a strip to a larger horizon

The true accounts share the same shortfall δ. Moving the unexposed seam
changes clocks but never the four port cardinalities, so we may use
different cuts for the two prefixes.
-/
namespace LangtonsAnt.RankPorts.Wide148Sight
open WideWord

def gap (w : WideWord) := 37 - w.P / 4

theorem charge_eq (w : WideWord) (hH : w.horizon = horizon) (s p : Bool) :
    money w.P s p + gap w = account s p := by
  have hp := w.limit
  rw [hH] at hp
  change w.P ≤ 148 at hp
  have hm := w.period
  have hz := w.pos
  cases s <;> cases p <;> simp [money, account, gap] <;> omega

theorem mass_total (w : WideWord) (hH : w.horizon = horizon) (s : Bool) :
    w.mass s w.span ≤ 74 := by
  have he := charge_eq w hH s false
  have ho := charge_eq w hH s true
  rw [mass, w.cost_total, w.cost_total]
  cases s <;> simp [account] at he ho <;> omega

theorem short_side (w : WideWord) (hH : w.horizon = horizon) (hw : 14 ≤ w.span) :
    ∃ s, w.mass s 7 ≤ quota s := by
  have he := w.cost_split true (d := 7) (n := w.span-7) (by omega) true
  have ho := w.cost_split true (d := 7) (n := w.span-7) (by omega) false
  have hx := w.mass_gap false (d := 7) (n := w.span-7) (by omega) (by omega)
  have ht := mass_total w hH true
  rw [mass, w.cost_total, w.cost_total] at ht
  simp only [mass, Bool.not_true, Bool.not_false] at he ho hx
  by_cases h : w.mass true 7 ≤ 38
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    simp [mass, quota] at h ⊢
    omega

theorem shape_recut (w : WideWord) (f s : Bool) (d k : Nat) (hk : k < w.P) :
    shape ((WideBand.recut w k hk).face f s d) = shape (w.face f s d) := by
  rw [face, face, WideRelabel.shape_rel, WideRelabel.shape_rel, WideBand.shape_recut]

def Cover : Prop :=
  ∀ (w : WideWord), w.horizon = horizon → 14 ≤ w.span →
    ∀ (f s : Bool) (d : Nat), d ≤ w.span → w.mass s d ≤ 21 →
    d ≤ 6 ∧ marked atlas s d (w.cost s d false) (w.cost s d true) (shape (w.face f s d)) = true

theorem Cover.partner_ok (ha : Cover) (w : WideWord)
    (hH : w.horizon = horizon) (hw : 14 ≤ w.span) (f s : Bool) {d : Nat} (hd : d ≤ w.span) :
    partner s d (account s false - w.cost s d false) (account s true - w.cost s d true)
      (shape (w.face f s d)) = true := by
  let n := w.span - d
  have he : d + n = w.span := by unfold n; omega
  have h₁ := w.cost_split s he true
  have h₂ := w.cost_split s he false
  have h₃ := charge_eq w hH s true
  have h₄ := charge_eq w hH s false
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rw [partner]
  split
  · rfl
  next h =>
    obtain ⟨hn, hh⟩ := ha w hH hw f (!s) n (by omega) (by unfold mass; omega)
    rw [ite_eq_right (by omega : ¬ d < 8)]
    have ho : odd d = odd n := by
      have := w.span_even
      by_cases hp : d % 2 = 1
      · simp [odd, hp, show n%2 = 1 by omega]
      · simp [odd, hp, show n%2 ≠ 1 by omega]
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.face f (!s) n) = y := of_decide_eq_true hxy
    subst y
    apply List.any_eq_true.mpr
    refine ⟨gap w, List.mem_range.mpr (by omega), List.any_eq_true.mpr
      ⟨n, List.mem_range.mpr (by omega), ?_⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [show account s true - w.cost s d true - gap w = w.cost (!s) n false by omega,
      show account s false - w.cost s d false - gap w = w.cost (!s) n true by omega]
    refine ⟨⟨by omega, ho⟩, List.any_eq_true.mpr ⟨_, hy, ?_⟩⟩
    rw [← w.face_opposite f s he, w.face_eq]
    exact compatible_ok (w.view_legal f s d)

end LangtonsAnt.RankPorts.Wide148Sight

/- original section: Wide148Coverage.lean -/

/-! # Soundness of the bounded two-ended search -/

namespace LangtonsAnt.RankPorts.Wide148Sight
open Packed

/-- The oriented scan has one fewer root case. -/
def Ordered (w : WideWord) (f s : Bool) :=
  (w.view f s 0 false).length ≤ (w.view f s 0 true).length

def Tracks (w : WideWord) (f s : Bool) (d : Nat) (c : Cursor) :=
  c.depth = d ∧ c.even = w.cost s d false ∧ c.oddCost = w.cost s d true ∧
    Models c.front (w.face f s d)

theorem tracks_start (w : WideWord) (f s : Bool) : Tracks w f s 0 start := by
  simp only [Tracks, start, w.cost_zero, w.face_zero]
  exact ⟨trivial,trivial,trivial,empty_models⟩

theorem Tracks.cap_cheap {w : WideWord} {f : Bool} {q : Query} {c : Cursor} {d : Nat}
    (h : Tracks w f q.side d c) (hc : q.cheap = true) (hm : w.mass q.side (d+1) ≤ 21) :
    w.cross q.side d ≤ q.cap c := by
  obtain ⟨_, he, ho, _⟩ := h
  rw [WideWord.mass_step, WideWord.mass] at hm
  simp only [Query.cap, hc, ↓reduceIte, he, ho]
  omega

theorem Tracks.cap_long {w : WideWord} {f : Bool} {q : Query} {c : Cursor} {d : Nat}
    (h : Tracks w f q.side d c) (hc : q.cheap = false) (hH : w.horizon = horizon)
    (hw : 14 ≤ w.span)
    (hd : d < 13) (hm : w.mass q.side 7 ≤ quota q.side) :
    w.cross q.side d ≤ q.cap c := by
  obtain ⟨h₀, he, ho, _⟩ := h
  have hs := w.mass_step q.side d
  have ht := w.mass_gap q.side (d := d+1) (n := w.span) (by omega) (by omega)
  have ht' := mass_total w hH q.side
  have ha := w.account_gap q.side (odd d) (d := d+1) (n := w.span) (by omega) (by omega)
  rw [w.cost_total, w.cost_step, ite_eq_left rfl] at ha
  have heq' := charge_eq w hH q.side (odd d)
  have hb : w.cross q.side d ≤
      (if odd d then account q.side true - w.cost q.side d true
        else account q.side false - w.cost q.side d false) - (13-d)/2 := by
    cases h' : odd d <;> rw [h'] at ha heq' <;> simp <;> omega
  simp only [Query.cap, hc, Bool.false_eq_true, ↓reduceIte, he, ho, h₀]
  have heq : w.cost q.side d false + w.cost q.side d true = w.mass q.side d := rfl
  simp only [heq]
  split
  · have h₆ := w.mass_gap q.side (d := d+1) (n := 7) (by omega) (by omega)
    omega
  · omega

/-- Every genuine strip with enough account follows a checked child. -/
theorem Tracks.follow {w : WideWord} {f : Bool} {q : Query} {c : Cursor} {d n : Nat}
    (h : Tracks w f q.side d c) (hv : q.verify (n+1) c = true)
    (hH : w.horizon = horizon) (hw : 14 ≤ w.span) (hk : w.CutAway q.side)
    (hd : d < 13) (hcap : w.cross q.side d ≤ q.cap c)
    (hlong : q.cheap = false → Cover ∧ Ordered w f q.side ∧ w.mass q.side 7 ≤ quota q.side) :
    ∃ c', Tracks w f q.side (d+1) c' ∧ q.verify n c' = true ∧
      (q.cheap = true → marked atlas q.side (d+1)
        (w.cost q.side (d+1) false) (w.cost q.side (d+1) true)
        (shape (w.face f q.side (d+1))) = true) := by
  obtain ⟨h₀, he, ho, hf⟩ := h
  have hfc : Models c.front (ports true (w.view f q.side d)) := by
    rw [w.face_eq] at hf
    exact hf
  obtain ⟨a, ha, b, hb, ts, hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.view f q.side d) by rw [h₀]; exact w.view_legal f q.side d)
    (w.view_small f q.side d) (cap := q.cap c)
    (fun i => by rw [w.view_flow]; exact hcap)
  let j := c.charge a.length b.length
  have hc : j = w.cross q.side d := by
    have hz := hm.size_flow hfc
    rw [w.view_flow] at hz
    change a.length + b.length = flow c.front true + w.cross q.side d at hz
    unfold j Cursor.charge
    omega
  have he' : c.e j = w.cost q.side (d+1) false := by
    rw [Cursor.e, h₀, hc, he, WideWord.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j = w.cost q.side (d+1) true := by
    rw [Cursor.o, h₀, hc, ho, WideWord.cost_step]
  have hu : q.allow c a.length b.length = true := by
    have hj : 0 < j := hc.symm ▸ w.cross_pos q.side (by omega : d < w.span)
    have hk' : j ≤ q.cap c := hc.symm ▸ hcap
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj, decide_eq_true hk'⟩, ?_⟩
    apply Bool.or_eq_true_iff.mpr
    cases hq : q.cheap
    · right
      obtain ⟨hat, hor, hquota⟩ := hlong hq
      have hn : nextShape c.front a.length b.length (odd d) =
          shape (w.face f q.side (d+1)) := by
        rw [w.face_step f _ _ hw hk hd, WideBand.shape_send]
        exact hm.next_shape hfc q.side (odd d)
      have hh := hat.partner_ok w hH hw f q.side (show d+1 ≤ w.span by omega)
      rw [← he', ← ho', ← hn, ← h₀] at hh
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, hh⟩
      · apply Bool.or_eq_true_iff.mpr
        by_cases hz : d = 0
        · right
          apply decide_eq_true
          have h₁ : a.length = (w.view f q.side d false).length := (hm.lanesEq false).size
          have h₂ : b.length = (w.view f q.side d true).length := (hm.lanesEq true).size
          rw [h₁,h₂,hz]
          exact hor
        · exact .inl (by simp [h₀,hz])
      · apply Bool.or_eq_true_iff.mpr
        by_cases hz : 7 ≤ d
        · exact .inl (decide_eq_true (by omega))
        · right
          apply decide_eq_true
          have hneed := w.need f q.side (d+1) hw hk (by omega)
          rw [show 7-(d+1) = 6-d by omega, WideWord.mass] at hneed
          rw [he', ho', h₀, hn]
          omega
    · exact .inl rfl
  have hs := Bulk.close_ok hm.raw_ok
  obtain ⟨hmarked, hnext⟩ := Query.take hv ha hb hu hs.consistent_eq
  let c' := q.advance c (a,b) (Bulk.close (raw (two a b)))
  have he'' : c'.even = w.cost q.side (d+1) false := he'
  have ho'' : c'.oddCost = w.cost q.side (d+1) true := ho'
  have h₀' : c'.depth = d+1 := congrArg (· + 1) h₀
  have hu' : Models c'.front (w.face f q.side (d+1)) := by
    rw [w.face_step f _ _ hw hk hd, hH]
    have hr := horizon.push_ok hm hs q.side (odd c.depth)
    have ht : odd d = odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c', ⟨h₀', he'', ho'', hu'⟩, hnext, fun hq => by
    rw [← he'', ← ho'', ← hu'.shape_eq, ← h₀']
    exact hmarked hq⟩

theorem cover_on_wall
    (hr : ∀ s, marked atlas s 0 0 0 (shape empty) = true)
    (ht : ∀ s, (Query.mk s true).verify 7 start = true)
    (w : WideWord) (hH : w.horizon = horizon) (hw : 14 ≤ w.span)
    (f s : Bool) (hk : w.CutAway s) (d : Nat) (hd : d ≤ w.span) (hm : w.mass s d ≤ 21) :
    d ≤ 6 ∧ marked atlas s d (w.cost s d false) (w.cost s d true) (shape (w.face f s d)) = true := by
  let q := Query.mk s true
  suffices ∃ c, Tracks w f s d c ∧ q.verify (7-d) c = true ∧
      marked atlas s d (w.cost s d false) (w.cost s d true) (shape (w.face f s d)) = true by
    obtain ⟨_, _, hv, hx⟩ := this
    have := Query.accept hv
    exact ⟨by omega, hx⟩
  induction d with
  | zero =>
    refine ⟨start, tracks_start w f s, ht s, ?_⟩
    rw [WideWord.cost_zero, WideWord.cost_zero, WideWord.face_zero]
    exact hr s
  | succ d ih =>
    have hi : w.mass s d ≤ 21 := by rw [w.mass_step] at hm; omega
    obtain ⟨c, hc, hv, _⟩ := ih (by omega) hi
    have hf := Query.accept hv
    rw [show 7-d = (7-(d+1))+1 by omega] at hv
    have hb := Tracks.cap_cheap (q := q) hc rfl hm
    obtain ⟨n, hn, hnext, he⟩ := Tracks.follow (q := q) hc hv hH hw hk (by omega) hb
      (fun h => False.elim ((by decide : true ≠ false) h))
    exact ⟨n, hn, hnext, he rfl⟩

theorem verified_cover
    (hr : ∀ s, marked atlas s 0 0 0 (shape empty) = true)
    (ht : ∀ s, (Query.mk s true).verify 7 start = true) : Cover := by
  intro w hH hw f s d hd hm
  obtain ⟨k, hk, hs⟩ := WideBand.seam w s
  have h := cover_on_wall hr ht (WideBand.recut w k hk) hH hw f s hs d hd hm
  rw [shape_recut] at h
  exact h

theorem long_dead (ha : Cover) (ht : ∀ s, (Query.mk s false).verify 13 start = true)
    (w : WideWord) (hH : w.horizon = horizon) (hw : 14 ≤ w.span)
    (f s : Bool) (hk : w.CutAway s) (hord : Ordered w f s)
    (hm : w.mass s 7 ≤ quota s) : False := by
  let q := Query.mk s false
  have hrun (d : Nat) (hd : d ≤ 13) : ∃ c, Tracks w f s d c ∧ q.verify (13-d) c = true := by
    induction d with
    | zero => exact ⟨start, tracks_start w f s, ht s⟩
    | succ d ih =>
      obtain ⟨c, hc, hv⟩ := ih (by omega)
      rw [show 13-d = (13-(d+1))+1 by omega] at hv
      have hb := Tracks.cap_long (q := q) hc rfl hH hw (by omega) hm
      obtain ⟨n, hn, hnext, _⟩ := Tracks.follow (q := q) hc hv hH hw hk (by omega) hb
        (fun _ => ⟨ha, hord, hm⟩)
      exact ⟨n, hn, hnext⟩
  obtain ⟨_, _, hv⟩ := hrun 13 (by decide)
  have := Query.accept hv
  omega

theorem verified_span (ha : Cover)
    (ht : ∀ s, (Query.mk s false).verify 13 start = true) (w : WideWord)
    (hH : w.horizon = horizon) : w.span ≤ 13 := by
  by_cases hw : 14 ≤ w.span
  · obtain ⟨s, hm⟩ := short_side w hH hw
    obtain ⟨k, hk, hs⟩ := WideBand.seam w s
    obtain ⟨f,hord⟩ := (WideBand.recut w k hk).view_order s
    exact False.elim (long_dead ha ht (WideBand.recut w k hk) hH hw f s hs hord hm)
  · omega

end LangtonsAnt.RankPorts.Wide148Sight

/- original section: Paired148Chart.lean -/

/-! A deeper shape chart for the top prefix. Bounds count crossings
only; compatible partners are checked without relying on clock order. -/
namespace LangtonsAnt.RankPorts.Paired148Chart
open Packed Wide148Sight

def bound : Nat := 27

def cap (c : Cursor) : Nat := bound-(c.even+c.oddCost)
def left (c : Cursor) := choose c.front (odd c.depth) (cap c) false
def right (c : Cursor) := choose c.front (odd c.depth) (cap c) true

def allow (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  decide (0<j) && decide (j≤cap c)

theorem bucket_mem {x : Lane} {xs : List Lane} (h : x ∈ xs) :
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


def options (c : Cursor) : Branches :=
  let rs := buckets (right c)
  (buckets (left c)).flatMap fun a =>
    rs.flatMap fun b =>
      if allow c a.1 b.1 then a.2.flatMap (fun x => b.2.map (x, ·)) else []

theorem mem_options {c : Cursor} {a b : Lane} (ha : a∈left c) (hb : b∈right c)
    (hu : allow c a.length b.length=true) : (a,b)∈options c := by
  obtain ⟨x,hx,ex,ax⟩ := bucket_mem ha
  obtain ⟨y,hy,ey,by'⟩ := bucket_mem hb
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  simp only [ex, ey, hu, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩

abbrev query (side : Bool) : Query := ⟨side,true⟩

def check (t : Atlas) (side : Bool) (next : Cursor → Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  match Bulk.guardedClose (raw (two z.1 z.2)) with
  | none => true
  | some m =>
    let b := (query side).advance c z m
    marked t side b.depth b.even b.oddCost (shape b.front) && next b

def verify (t : Atlas) (side : Bool) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1, c => (options c).all (check t side (verify t side n) c)

variable {side : Bool}

theorem verify_pos {t : Atlas} {n : Nat} {c : Cursor} (h : verify t side n c=true) :
    0<n := by cases n <;> simp [verify] at h ⊢

theorem cover_step {w : WideWord} {f : Bool} {t : Atlas} {c : Cursor} {d n : Nat}
    (h : Wide148Sight.Tracks w f side d c) (hv : verify t side (n+1) c = true)
    (hH : w.horizon = horizon) (hw : 14 ≤ w.span) (hk : w.CutAway side)
    (hd : d < 13) (hcap : w.mass side (d+1) ≤ bound) :
    ∃ c', Wide148Sight.Tracks w f side (d+1) c' ∧ verify t side n c' = true ∧
      marked t side (d+1) (w.cost side (d+1) false) (w.cost side (d+1) true)
        (shape (w.face f side (d+1))) = true := by
  obtain ⟨h₀,he,ho,hf⟩ := h
  have hfc : Models c.front (ports true (w.view f side d)) := by
    rw [w.face_eq] at hf; exact hf
  have hbudget : w.cross side d≤cap c := by
    rw [WideWord.mass_step,WideWord.mass] at hcap
    unfold cap
    omega
  obtain ⟨a, ha, b, hb, ts, hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.view f side d) by rw [h₀]; exact w.view_legal f side d)
    (w.view_small f side d) (cap := cap c)
    (fun i => by rw [w.view_flow]; exact hbudget)
  let j := c.charge a.length b.length
  have hc : j = w.cross side d := by
    have hz := hm.size_flow hfc
    rw [w.view_flow] at hz
    change a.length + b.length = flow c.front true + w.cross side d at hz
    unfold j Cursor.charge
    omega
  have he' : c.e j = w.cost side (d+1) false := by
    rw [Cursor.e, h₀, hc, he, WideWord.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j = w.cost side (d+1) true := by
    rw [Cursor.o, h₀, hc, ho, WideWord.cost_step]
  have hu : allow c a.length b.length = true := by
    have hj : 0 < j := hc.symm ▸ w.cross_pos side (by omega : d < w.span)
    have hk' : j ≤ cap c := hc.symm ▸ hbudget
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hj, decide_eq_true hk'⟩
  have mem := mem_options ha hb hu
  rw [verify,List.all_eq_true] at hv
  have hchoose := hv _ mem
  rw [check,Bulk.guardedClose_eq_on_model hm.raw_ok] at hchoose
  have hs := Bulk.close_ok hm.raw_ok
  let c' := (query side).advance c (a,b) (Bulk.close (raw (two a b)))
  have hmarked : marked t side c'.depth c'.even c'.oddCost (shape c'.front)=true :=
    (Bool.and_eq_true_iff.mp hchoose).1
  have hnext : verify t side n c'=true := (Bool.and_eq_true_iff.mp hchoose).2
  have he'' : c'.even = w.cost side (d+1) false := he'
  have ho'' : c'.oddCost = w.cost side (d+1) true := ho'
  have h₀' : c'.depth = d+1 := congrArg (· + 1) h₀
  have hu' : Models c'.front (w.face f side (d+1)) := by
    rw [w.face_step f _ _ hw hk hd, hH]
    have hr := horizon.push_ok hm hs side (odd c.depth)
    have ht : odd d = odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  refine ⟨c',⟨h₀',he'',ho'',hu'⟩,hnext,?_⟩
  simpa only [he'',ho'',hu'.shape_eq,h₀'] using hmarked

def CoverSide (t : Atlas) (side : Bool) : Prop :=
  ∀ (w : WideWord), w.horizon=horizon → 14≤w.span →
    ∀ (f : Bool) (d : Nat), d≤w.span → w.mass side d≤bound →
      d≤10 ∧ marked t side d (w.cost side d false) (w.cost side d true)
        (shape (w.face f side d))=true

theorem cover_on_wall {t : Atlas}
    (hroot : marked t side 0 0 0 (shape empty)=true)
    (hcheck : verify t side 11 start=true)
    (w : WideWord) (hH : w.horizon=horizon) (hw : 14≤w.span)
    (f : Bool) (hk : w.CutAway side) (d : Nat) (hd : d≤w.span)
    (hm : w.mass side d≤bound) :
    d≤10 ∧ marked t side d (w.cost side d false) (w.cost side d true)
      (shape (w.face f side d))=true := by
  suffices ∃ c, Wide148Sight.Tracks w f side d c ∧ verify t side (11-d) c=true ∧
      marked t side d (w.cost side d false) (w.cost side d true)
        (shape (w.face f side d))=true by
    obtain ⟨_,_,hv,hm⟩ := this
    exact ⟨by have := verify_pos hv;omega,hm⟩
  induction d with
  | zero =>
    refine ⟨start,Wide148Sight.tracks_start w f side,hcheck,?_⟩
    rw [WideWord.cost_zero,WideWord.cost_zero,WideWord.face_zero]
    exact hroot
  | succ d ih =>
    have hi : w.mass side d≤bound := by rw [w.mass_step] at hm;omega
    obtain ⟨c,hc,hv,_⟩ := ih (by omega) hi
    have hs := verify_pos hv
    rw [show 11-d=(11-(d+1))+1 by omega] at hv
    exact cover_step hc hv hH hw hk (by omega) hm

theorem verified {t : Atlas}
    (hroot : marked t side 0 0 0 (shape empty)=true)
    (hcheck : verify t side 11 start=true) : CoverSide t side := by
  intro w hH hw f d hd hm
  obtain ⟨k,hk,hs⟩ := WideBand.seam w side
  have hh := cover_on_wall hroot hcheck (WideBand.recut w k hk) hH hw f hs d hd hm
  rw [shape_recut] at hh
  exact hh

#print axioms verified
end LangtonsAnt.RankPorts.Paired148Chart

/- original section: Paired148CutBudget.lean -/

namespace LangtonsAnt.RankPorts.Paired148CutBudget
open Packed Wide148Sight

abbrev query (side : Bool) : Query := ⟨side,false⟩

variable {side : Bool} {m : Nat}

def quotaAt (m : Nat) (side : Bool) : Nat :=
  if m=14 then (if side then 37 else 36)
  else if side then 37-2*(m-16) else 42

def partner (t : Atlas) (m : Nat) (side : Bool) (d e o : Nat) (x : Shape) : Bool :=
  if Paired148Chart.bound<e+o then true else
    let n := m-d
    (t (!side) n o e).any (compatible (odd d) x)

theorem partner_ok {t : Atlas} (ha : Paired148Chart.CoverSide t (!side)) (w : WideWord)
    (hH : w.horizon=horizon) (hP : w.P=148) (hFloor : 14≤m) (hw : w.span=m) (f : Bool) {d : Nat}
    (hd : d≤w.span) :
    partner t m side d (account side false-w.cost side d false)
      (account side true-w.cost side d true) (shape (w.face f side d))=true := by
  let n := w.span-d
  have he : d+n=w.span := by dsimp [n];omega
  have h₁ := w.cost_split side he true
  have h₂ := w.cost_split side he false
  have h₃ := charge_eq w hH side true
  have h₄ := charge_eq w hH side false
  simp only [Bool.not_false,Bool.not_true] at h₁ h₂
  rw [partner]
  split
  · rfl
  next h =>
    obtain ⟨hn,hh⟩ := ha w hH (by omega) f n (by omega) (by unfold WideWord.mass; omega)
    obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.face f (!side) n)=y := of_decide_eq_true hxy
    subst y
    have hn' : m-d=n := by omega
    rw [hn']
    apply List.any_eq_true.mpr
    have hg : gap w=0 := by simp [gap,hP]
    rw [show account side true-w.cost side d true=w.cost (!side) n false by omega,
      show account side false-w.cost side d false=w.cost (!side) n true by omega]
    refine ⟨_,hy,?_⟩
    have hs := w.face_opposite f side he
    change ports false (w.view f side d)=w.face f (!side) n at hs
    rw [←hs,w.face_eq]
    exact compatible_ok (w.view_legal f side d)

def extra (t : Atlas) (m : Nat) (side : Bool) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  partner t m side (c.depth+1)
    (account side false-c.e j) (account side true-c.o j)
    (nextShape c.front x y (odd c.depth))

def rest (d n : Nat) : Nat := n-(d+1)+2*((n-1)/2-(d+1)/2)

def cap (m : Nat) (side : Bool) (c : Cursor) : Nat :=
  let spent := c.even+c.oddCost
  let allowed := if odd c.depth then account side true - c.oddCost
      else account side false - c.even
  let now := min (allowed - (m-(c.depth+1))/2) (74-spent-rest c.depth m)
  if c.depth<7 then min now (quotaAt m side-spent-rest c.depth 7) else now

def nineFloor (side : Bool) : Nat := if side then 32 else 37

def nineOK (side : Bool) (c : Cursor) (j : Nat) : Bool :=
  c.depth != 8 || decide (nineFloor side ≤ c.e j + c.o j)

theorem nineFloor_sound (w : WideWord) (s : Bool) (hw : 9≤w.span) :
    nineFloor s≤w.mass s 9 := by
  cases s
  · exact w.lower_nine TwinWall.lower_checked hw
  · change 32≤w.mass true 9
    rw [w.mass_twin_charge]
    have hc := w.span_cast
    exact TwinWall.upper_nine w.ok w.drift (by unfold layerWidth; omega)

def left (m : Nat) (side : Bool) (c : Cursor) := choose c.front (odd c.depth) (cap m side c) false
def right (m : Nat) (side : Bool) (c : Cursor) := choose c.front (odd c.depth) (cap m side c) true

def Pairs (w : WideWord) (side : Bool) : Prop :=
  ∀ k, 0<k → k<w.span → k%2=0 → 4≤w.cross side (k-1)+w.cross side k

theorem cap_sound {w : WideWord} {f s : Bool} {d : Nat} {c : Cursor}
    (h : Wide148Sight.Tracks w f s d c) (hH : w.horizon=horizon) (hFloor : 14≤m) (hw : w.span=m)
    (hd : d<13) (hq : w.mass s 7≤quotaAt m s) (hpairs : Pairs w s) :
    w.cross s d≤cap m s c := by
  obtain ⟨h₀,h₁,h₂,_⟩ := h
  have ht := w.mass_gap_of_pairs s hpairs (d:=d+1) (n:=m) (by omega) (by omega)
  have hR := w.mass_gap s (d:=m) (n:=w.span) (by omega) (by omega)
  have htot := mass_total w hH s
  rw [w.mass_step,WideWord.mass] at ht
  have ha := w.account_gap s (odd d) (d:=d+1) (n:=m) (by omega) (by omega)
  rw [← hw, w.cost_total, w.cost_step, ite_eq_left rfl] at ha
  simp only [hw] at ha
  have hc := charge_eq w hH s (odd d)
  have ho : w.cross s d ≤
      (if odd d then account s true - w.cost s d true
        else account s false - w.cost s d false) - (m-(d+1))/2 := by
    cases hb : odd d <;> rw [hb] at ha hc <;> simp <;> omega
  simp only [cap, rest, h₀, h₁, h₂]
  by_cases hlt : d<7
  · simp only [hlt, ↓reduceIte]
    have h₇ := w.mass_gap_of_pairs s hpairs (d:=d+1) (n:=7) (by omega) (by omega)
    rw [w.mass_step,WideWord.mass] at h₇
    apply Nat.le_min.mpr
    refine ⟨Nat.le_min.mpr ⟨ho,by omega⟩,by omega⟩
  · simp only [hlt, ↓reduceIte]
    exact Nat.le_min.mpr ⟨ho,by omega⟩

def admit (m : Nat) (side : Bool) (c : Cursor) (x y : Nat) : Bool :=
  let j := c.charge x y
  let u := nextShape c.front x y (odd c.depth)
  decide (0<j) && decide (j≤cap m side c) &&
    ((c.depth != 0 || decide (x≤y)) &&
      (decide (7≤c.depth) ||
        decide (c.e j+c.o j+Peek.reserve (6-c.depth) (odd (c.depth+1)) u≤quotaAt m side)))

def options (t : Atlas) (m : Nat) (side : Bool) (c : Cursor) : Branches :=
  let rs := buckets (right m side c)
  (buckets (left m side c)).flatMap fun a =>
    rs.flatMap fun b =>
      if admit m side c a.1 b.1 && visitOK c.depth a.1 b.1 && nineOK side c (c.charge a.1 b.1) && extra t m side c a.1 b.1
      then a.2.flatMap (fun x => b.2.map (x, ·)) else []

def check (side : Bool) (next : Cursor→Bool) (c : Cursor) (z : Lane × Lane) : Bool :=
  match Bulk.guardedClose (raw (two z.1 z.2)) with
  | none => true
  | some m => next ((query side).advance c z m)

def verify (t : Atlas) (m : Nat) (side : Bool) : Nat → Cursor → Bool
  | 0, _ => false
  | n+1,c => (options t m side c).all (check side (verify t m side n) c)

theorem verify_pos {t : Atlas} {n : Nat} {c : Cursor} (h : verify t m side n c=true) :
    0<n := by cases n <;> simp [verify] at h ⊢

private theorem mem_options {t : Atlas} {c : Cursor} {a b : Lane}
    (ha : a∈left m side c) (hb : b∈right m side c)
    (hu : admit m side c a.length b.length=true)
    (ht : visitOK c.depth a.length b.length=true)
    (hn : nineOK side c (c.charge a.length b.length)=true)
    (hv : extra t m side c a.length b.length=true) :
    (a,b)∈options t m side c := by
  obtain ⟨x,hx,ex,ax⟩ := Paired148Chart.bucket_mem ha
  obtain ⟨y,hy,ey,by'⟩ := Paired148Chart.bucket_mem hb
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,?_⟩⟩
  simp only [ex,ey,hu,hv,ht,hn,Bool.and_self,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨a,ax,List.mem_map_of_mem by'⟩

theorem follow {w : WideWord} {f : Bool} {t : Atlas} {c : Cursor} {d n : Nat}
    (h : Wide148Sight.Tracks w f side d c) (hv : verify t m side (n+1) c=true)
    (hH : w.horizon=horizon) (hP : w.P=148) (hFloor : 14≤m) (hw : w.span=m) (hk : w.CutAway side)
    (hd : d<13) (hquota : w.mass side 7≤quotaAt m side)
    (hchart : Paired148Chart.CoverSide t (!side)) (hor : Ordered w f side) (hpairs : Pairs w side) :
    ∃ c', Wide148Sight.Tracks w f side (d+1) c' ∧ verify t m side n c'=true := by
  have hcap := cap_sound h hH hFloor hw hd hquota hpairs
  obtain ⟨h₀,he,ho,hf⟩ := h
  have hw14 : 14≤w.span := by omega
  have hfc : Models c.front (ports true (w.view f side d)) := by
    rw [w.face_eq] at hf
    exact hf
  obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hfc
    (show Legal (odd c.depth) (w.view f side d) by rw [h₀]; exact w.view_legal f side d)
    (w.view_small f side d) (cap := cap m side c)
    (fun i => by rw [w.view_flow]; exact hcap)
  let j := c.charge a.length b.length
  have hc : j = w.cross side d := by
    have hz := hm.size_flow hfc
    rw [w.view_flow] at hz
    change a.length+b.length=flow c.front true+w.cross side d at hz
    unfold j Cursor.charge
    omega
  have he' : c.e j=w.cost side (d+1) false := by
    rw [Cursor.e,h₀,hc,he,WideWord.cost_step]
    cases odd d <;> rfl
  have ho' : c.o j=w.cost side (d+1) true := by
    rw [Cursor.o,h₀,hc,ho,WideWord.cost_step]
  have hn : nextShape c.front a.length b.length (odd d)=shape (w.face f side (d+1)) := by
    rw [w.face_step f _ _ hw14 hk hd,WideBand.shape_send]
    exact hm.next_shape hfc side (odd d)
  have hu : admit m side c a.length b.length=true := by
    have hj : 0<j := hc.symm ▸ w.cross_pos side (by omega : d<w.span)
    have hk' : j≤cap m side c := hc.symm ▸ hcap
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj,decide_eq_true hk'⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · apply Bool.or_eq_true_iff.mpr
      by_cases hz : d=0
      · right
        apply decide_eq_true
        have h₁ : a.length=(w.view f side d false).length := (hm.lanesEq false).size
        have h₂ : b.length=(w.view f side d true).length := (hm.lanesEq true).size
        rw [h₁,h₂,hz]
        exact hor
      · exact .inl (by simp [h₀,hz])
    · apply Bool.or_eq_true_iff.mpr
      by_cases hz : 7≤d
      · exact .inl (decide_eq_true (by omega))
      · right
        apply decide_eq_true
        change c.e j + c.o j +
          Peek.reserve (6-c.depth) (odd (c.depth+1))
            (nextShape c.front a.length b.length (odd c.depth)) ≤ quotaAt m side
        have hneed := w.need f side (d+1) hw14 hk (by omega)
        rw [show 7-(d+1)=6-d by omega,WideWord.mass] at hneed
        rw [he',ho',h₀,hn]
        omega
  have hex : extra t m side c a.length b.length=true := by
    change partner t m side (c.depth+1) (account side false-c.e j)
      (account side true-c.o j) (nextShape c.front a.length b.length (odd c.depth))=true
    rw [h₀,he',ho',hn]
    exact partner_ok hchart w hH hP hFloor hw f (by omega)
  have hvisit : visitOK c.depth a.length b.length=true := by
    rw [h₀]; exact w.placed_visitOK (by omega) hf hm
  have h9 : nineOK side c j=true := by
    unfold nineOK
    apply Bool.or_eq_true_iff.mpr
    by_cases he : c.depth=8
    · right
      apply decide_eq_true
      rw [he',ho',show d+1=9 by omega]
      exact nineFloor_sound w side (by omega)
    · exact .inl (by simp [he])
  have hmem : (a,b)∈options t m side c := mem_options ha hb hu hvisit h9 hex
  rw [verify,List.all_eq_true] at hv
  have hchoose := hv _ hmem
  rw [check,Bulk.guardedClose_eq_on_model hm.raw_ok] at hchoose
  have hs := Bulk.close_ok hm.raw_ok
  let c' := (query side).advance c (a,b) (Bulk.close (raw (two a b)))
  have he'' : c'.even=w.cost side (d+1) false := he'
  have ho'' : c'.oddCost=w.cost side (d+1) true := ho'
  have h₀' : c'.depth=d+1 := congrArg (·+1) h₀
  have hu' : Models c'.front (w.face f side (d+1)) := by
    rw [w.face_step f _ _ hw14 hk hd,hH]
    have hr := horizon.push_ok hm hs side (odd c.depth)
    have ht : odd d=odd c.depth := congrArg odd h₀.symm
    rw [ht]
    exact hr
  exact ⟨c',⟨h₀',he'',ho'',hu'⟩,hchoose⟩

theorem dead {t : Atlas} {N : Nat} (hN : N≤13) (hchart : Paired148Chart.CoverSide t (!side))
    (hcheck : verify t m side N start=true) (w : WideWord) (hH : w.horizon=horizon) (hP : w.P=148)
    (hFloor : 14≤m) (hw : w.span=m) (f : Bool) (hk : w.CutAway side)
    (hord : Ordered w f side) (hbudget : w.mass side 7≤quotaAt m side) (hpairs : Pairs w side) : False := by
  have hrun (d : Nat) (hd : d≤N) : ∃ c, Wide148Sight.Tracks w f side d c ∧ verify t m side (N-d) c=true := by
    induction d with
    | zero => exact ⟨start,Wide148Sight.tracks_start w f side,hcheck⟩
    | succ d ih =>
      obtain ⟨c,hc,hv⟩ := ih (by omega)
      rw [show N-d=(N-(d+1))+1 by omega] at hv
      exact follow hc hv hH hP hFloor hw hk (by omega) hbudget hchart hord hpairs
  obtain ⟨_,_,hv⟩ := hrun N (by omega)
  have := verify_pos hv
  omega

#print axioms nineFloor_sound
#print axioms cap_sound
#print axioms partner_ok
#print axioms dead

end LangtonsAnt.RankPorts.Paired148CutBudget

/- original section: Paired148CutBudgetWork.lean -/


namespace LangtonsAnt.RankPorts.Paired148CutBudget
open Packed Wide148Sight

def plan (t : Atlas) (m : Nat) (s : Bool) : ChartWork.Spec :=
  ⟨options t m s, fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map ((query s).advance c z),
    fun _ => true⟩

theorem plan_eq (t : Atlas) (m : Nat) (s : Bool) (n : Nat) (c : Cursor) :
    (plan t m s).verify n c = verify t m s n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ChartWork.Spec.verify, verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [ChartWork.Spec.check, plan, check, he]
    | some a =>
      simp only [ChartWork.Spec.check, plan, check, he, Option.map_some, Bool.true_and]
      let k := (query s).advance c z a
      change (plan t m s).verify n k = verify t m s n k
      exact ih _
#print axioms plan_eq
end LangtonsAnt.RankPorts.Paired148CutBudget

/- original section: Paired148Replay.lean -/

namespace LangtonsAnt.RankPorts.Paired148Replay
open Packed

def chart (t : Atlas) (s : Bool) : ChartWork.Spec :=
  ⟨Paired148Chart.options,fun c z =>
    (Bulk.guardedClose (raw (two z.1 z.2))).map ((Paired148Chart.query s).advance c z),
    fun b => marked t s b.depth b.even b.oddCost (shape b.front)⟩

theorem chart_eq (t : Atlas) (s : Bool) (n : Nat) (c : Cursor) :
    (chart t s).verify n c=Paired148Chart.verify t s n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ChartWork.Spec.verify,Paired148Chart.verify]
    refine List.all_congr rfl ?_
    intro z
    cases he : Bulk.guardedClose (raw (two z.1 z.2)) with
    | none => simp [ChartWork.Spec.check,chart,Paired148Chart.check,he]
    | some m =>
      simp only [ChartWork.Spec.check,chart,Paired148Chart.check,he,Option.map_some]
      let k := (Paired148Chart.query s).advance c z m
      change (marked t s k.depth k.even k.oddCost (shape k.front) &&
        (chart t s).verify n k) = (marked t s k.depth k.even k.oddCost (shape k.front) &&
        Paired148Chart.verify t s n k)
      rw [ih]

end LangtonsAnt.RankPorts.Paired148Replay

/- original section: Paired148Bridge.lean -/

namespace LangtonsAnt.RankPorts.Paired148CutBudget
open Packed Wide148Sight
set_option maxHeartbeats 20000000

private theorem dead_on_side {t : Atlas} {m N : Nat} {s : Bool} (hN : N≤13)
    (hchart : Paired148Chart.CoverSide t (!s)) (hfull : verify t m s N start=true)
    (w : WideWord) (hH : w.horizon=horizon) (hp : w.P=148)
    (hFloor : 14≤m) (hw : w.span=m) (hb : w.mass s 7≤quotaAt m s) : False := by
  obtain ⟨k,hk,hcut⟩ := WideBand.seam w s
  let z := WideBand.recut w k hk
  obtain ⟨f,hor⟩ := z.view_order s
  exact dead hN hchart hfull z hH hp hFloor hw f hcut hor hb
    (fun _ h₀ h₁ h₂ => z.cross_four s h₀ h₁ h₂)

theorem upper_budget {m : Nat} (w : WideWord) (hp : w.P=148)
    (hw : w.span=m) (hm : m=16 ∨ m=18) : w.mass true 7≤quotaAt m true := by
  have hs : (w.span : Int)=layerWidth w.P w.read := w.span_cast
  have hmin : 16≤w.span := by rcases hm with rfl|rfl <;> omega
  have ht := TwinWall.lower_nine w.ok w.drift (by rw [←hs];omega)
  have hb := TwinWall.paired_budget w.ok w.drift (d:=7) (n:=9) (by rw [←hs];omega)
  rw [← w.mass_twin_charge,←w.mass_twin_charge] at hb
  rw [← w.mass_twin_charge] at ht
  rw [←hs,Int.toNat_natCast,hw,hp] at hb
  rcases hm with rfl|rfl
  · change w.mass true 7≤37
    omega
  · change w.mass true 7≤33
    omega

theorem checked_span_if_18 {t : Atlas}
    (hchart : ∀ s, Paired148Chart.CoverSide t s)
    (h14t : verify t 14 true 13 start=true) (h14b : verify t 14 false 13 start=true)
    (h16 : verify t 16 true 13 start=true) (h18 : verify t 18 true 11 start=true)
    {r : Nat→Bool} (h : ConsistentWord 148 r) (hd : wordDrift 148 r=(2,-2))
    (hwidth : layerWidth 148 r ≤ 18) : layerWidth 148 r≤13 := by
  let w : WideWord := ⟨148,r,h,hd,horizon,by decide,0,h.pos_period⟩
  have hs := w.span_cast
  have he := w.span_even
  apply Classical.byContradiction
  intro hl
  have hW : (w.span:Int)=layerWidth 148 r := hs
  have hle : w.span≤18 := by omega
  have hCases : w.span=14 ∨ w.span=16 ∨ w.span=18 := by omega
  rcases hCases with hw|hw|hw
  · have hb := w.odd_window_reserve true (q:=7) (by decide) (by omega)
    have hPW : w.P=148 := rfl
    simp only [hw, Bool.not_true, hPW] at hb
    change w.mass true 7+w.mass false 7≤74 at hb
    by_cases ht : w.mass true 7≤37
    · exact dead_on_side (by decide) (hchart false) h14t w rfl rfl (by decide) hw ht
    · have hb' : w.mass false 7≤36 := by omega
      exact dead_on_side (by decide) (hchart true) h14b w rfl rfl (by decide) hw hb'
  · exact dead_on_side (by decide) (hchart false) h16 w rfl rfl (by decide) hw
      (upper_budget w rfl hw (.inl rfl))
  · exact dead_on_side (by decide) (hchart false) h18 w rfl rfl (by decide) hw
      (upper_budget w rfl hw (.inr rfl))

theorem checked_span_if_16 {t : Atlas}
    (hchart : ∀ s, Paired148Chart.CoverSide t s)
    (h14t : verify t 14 true 13 start=true) (h14b : verify t 14 false 13 start=true)
    (h16 : verify t 16 true 13 start=true)
    {r : Nat→Bool} (h : ConsistentWord 148 r) (hd : wordDrift 148 r=(2,-2))
    (hwidth : layerWidth 148 r ≤ 16) : layerWidth 148 r≤13 := by
  let w : WideWord := ⟨148,r,h,hd,horizon,by decide,0,h.pos_period⟩
  have hs := w.span_cast
  have he := w.span_even
  apply Classical.byContradiction
  intro hl
  have hW : (w.span:Int)=layerWidth 148 r := hs
  have hle : w.span≤16 := by omega
  have hCases : w.span=14 ∨ w.span=16 := by omega
  rcases hCases with hw|hw
  · have hb := w.odd_window_reserve true (q:=7) (by decide) (by omega)
    have hPW : w.P=148 := rfl
    simp only [hw, Bool.not_true, hPW] at hb
    change w.mass true 7+w.mass false 7≤74 at hb
    by_cases ht : w.mass true 7≤37
    · exact dead_on_side (by decide) (hchart false) h14t w rfl rfl (by decide) hw ht
    · have hb' : w.mass false 7≤36 := by omega
      exact dead_on_side (by decide) (hchart true) h14b w rfl rfl (by decide) hw hb'
  · exact dead_on_side (by decide) (hchart false) h16 w rfl rfl (by decide) hw
      (upper_budget w rfl hw (.inl rfl))
#print axioms upper_budget
#print axioms checked_span_if_18
#print axioms checked_span_if_16
end LangtonsAnt.RankPorts.Paired148CutBudget

/- original section: SharedChart148.lean -/

namespace LangtonsAnt.RankPorts.SharedChart
open Packed

theorem from136_to148 {t : Atlas} {s : Bool}
    (hroot : marked t s 0 0 0 (shape empty)=true)
    (hcheck : Paired136Chart.verify t s 11 start=true) :
    Paired148Chart.CoverSide t s := by
  intro w _ _ f d hd hm
  obtain ⟨h,hh⟩ := universal_cover hroot hcheck w f d hd hm
  exact ⟨by omega,hh⟩

#print axioms from136_to148
end LangtonsAnt.RankPorts.SharedChart

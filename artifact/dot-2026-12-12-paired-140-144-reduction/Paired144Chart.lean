import Wide144Coverage
import BulkGuarded

/-! A deeper shape chart for the top prefix. Bounds count crossings
only; compatible partners are checked without relying on clock order. -/
namespace LangtonsAnt.RankPorts.Paired144Chart
open Packed Wide144Sight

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
    (h : Tracks w f side d c) (hv : verify t side (n+1) c = true)
    (hH : w.horizon = horizon) (hw : 14 ≤ w.span) (hk : w.CutAway side)
    (hd : d < 13) (hcap : w.mass side (d+1) ≤ bound) :
    ∃ c', Tracks w f side (d+1) c' ∧ verify t side n c' = true ∧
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
  suffices ∃ c, Tracks w f side d c ∧ verify t side (11-d) c=true ∧
      marked t side d (w.cost side d false) (w.cost side d true)
        (shape (w.face f side d))=true by
    obtain ⟨_,_,hv,hm⟩ := this
    exact ⟨by have := verify_pos hv;omega,hm⟩
  induction d with
  | zero =>
    refine ⟨start,tracks_start w f side,hcheck,?_⟩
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
end LangtonsAnt.RankPorts.Paired144Chart

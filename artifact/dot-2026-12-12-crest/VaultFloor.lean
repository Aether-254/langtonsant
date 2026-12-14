import VaultGeometry

/-! # Simultaneous lower-wall checks at depths seven and eight -/
namespace LangtonsAnt.RankPorts.Vault.Floor
open Packed


def cap (c : Triad.Cursor) := 28 - (c.e+c.o) - (7-c.d)

def pool (c : Triad.Cursor) (r : Triad.Rail) :=
  Triad.choose c.f (odd c.d) (cap c) r

def basic (c : Triad.Cursor) (x y z : Nat) : Bool :=
  let j := c.charge x y z
  0 < j && j ≤ cap c && (c.d != 0 || x ≤ y && y ≤ z)

def possible (d : Nat) (m : Triad.Mark) : Bool :=
  m.total + Triad.reserve (8-d) (odd d) m.sig ≤ 28 ||
    (d ≤ 7 && m.total + Triad.reserve (7-d) (odd d) m.sig ≤ 23)

def allow (c : Triad.Cursor) (x y z : Nat) : Bool :=
  basic c x y z && possible (c.d+1) (c.mark false x y z)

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

def options (c : Triad.Cursor) : Triad.Branches :=
  let bs := buckets (pool c .blue)
  let cs := buckets (pool c .gold)
  (buckets (pool c .red)).flatMap fun a =>
    bs.flatMap fun b => cs.flatMap fun g =>
      if allow c a.1 b.1 g.1 then
        a.2.flatMap (fun x => b.2.flatMap (fun y => g.2.map (x,y,·))) else []


def advance (c : Triad.Cursor) (t : Triad.Branch) (m : Table) : Triad.Cursor :=
  (Triad.Query.mk Triad.chart false).advance c t m

def accept (c : Triad.Cursor) (t : Triad.Branch) : Bool :=
  c.d != 6 || 24 ≤ (c.mark false t.1.length t.2.1.length t.2.2.length).total

def check (next : Triad.Cursor → Bool) (c : Triad.Cursor) (t : Triad.Branch) :=
  let m := Triad.matrix t
  if consistent m then accept c t && next (advance c t m) else true

def verify : Nat → Triad.Cursor → Bool
  | 0, _ => false
  | n+1, c => (options c).all (check (verify n) c)

theorem take {c : Triad.Cursor} {n : Nat} {a b g : Lane}
    (h : verify (n+1) c = true) (ha : a ∈ pool c .red)
    (hb : b ∈ pool c .blue) (hg : g ∈ pool c .gold)
    (hu : allow c a.length b.length g.length = true)
    (hm : consistent (Triad.matrix (a,b,g)) = true) :
    (c.d = 6 → 24 ≤ (c.mark false a.length b.length g.length).total) ∧
      verify n (advance c (a,b,g) (Triad.matrix (a,b,g))) = true := by
  have he : (a,b,g) ∈ options c := by
    obtain ⟨x,hx,ex,ax⟩ := bucket_mem ha
    obtain ⟨y,hy,ey,by'⟩ := bucket_mem hb
    obtain ⟨z,hz,ez,gz⟩ := bucket_mem hg
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩⟩
    simp only [ex, ey, ez, hu, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨a,ax,List.mem_flatMap.mpr ⟨b,by',List.mem_map_of_mem gz⟩⟩
  rw [verify, List.all_eq_true] at h
  have hc := h (a,b,g) he
  simp only [check,hm,↓reduceIte,Bool.and_eq_true,accept,Bool.or_eq_true,
    bne_iff_ne,decide_eq_true_eq] at hc
  exact ⟨fun hq => hc.1.resolve_left (by omega),hc.2⟩

structure Work where
  fuel : Nat
  cursor : Triad.Cursor
  xs : Triad.Branches

def Work.good (g : Work) : Prop :=
  g.xs.all (check (verify g.fuel) g.cursor) = true

instance (g : Work) : Decidable g.good := inferInstanceAs (Decidable (_=true))

def Work.root (fuel : Nat) (c : Triad.Cursor) : Work := ⟨fuel,c,options c⟩

def Work.take (g : Work) (n : Nat) : Work := {g with xs := g.xs.take n}
def Work.drop (g : Work) (n : Nat) : Work := {g with xs := g.xs.drop n}

def Work.first (g : Work) : Triad.Branch := pick g.xs 0 ([],[],[])

def Work.step (g : Work) : Work :=
  Work.root (g.fuel-1) (advance g.cursor g.first (Triad.matrix g.first))

theorem Work.join {g : Work} (n : Nat) (hl : (g.take n).good) (hr : (g.drop n).good) : g.good :=
  Triad.divide n hl hr

theorem Work.done {c : Triad.Cursor} {fuel : Nat}
    (h : (Work.root fuel c).good) : verify (fuel+1) c=true := h

theorem Work.dive {g : Work} (hf : 0<g.fuel)
    (hs : g.xs.length == 1 && accept g.cursor g.first) (hy : g.step.good) : g.good := by
  have he := done hy
  have he' : g.fuel-1+1=g.fuel := by omega
  change verify (g.fuel-1+1) (advance g.cursor g.first (Triad.matrix g.first)) = true at he
  rw [he'] at he
  obtain ⟨hlen,hg⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (eq_of_beq hlen)
  have hz' : g.first = z := by rw [Work.first,hz];rfl
  rw [hz'] at he hg
  rw [Work.good,hz,List.all_cons,List.all_nil,Bool.and_true,check]
  split
  · exact Bool.and_eq_true_iff.mpr ⟨hg,he⟩
  · rfl

def floorWork := Work.root 7 Triad.start

end LangtonsAnt.RankPorts.Vault.Floor

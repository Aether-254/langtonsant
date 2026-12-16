import QuietRankEdge

/-!
# Several observations, one reference coloring

Each observation may select its own duplicate-free list of
sites differing at its center, always relative to snapshot 0.
The pooled list contains the union once, not the concatenation.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue hue part)
open RankArea (height)
open RankClip (left right phase pulse)
noncomputable section

structure View where
  time : Nat
  sites : List Point

def Sound (s : State) (e : View) :=
  e.sites.Nodup ∧ ∀ p∈e.sites, s.board p≠(run s e.time).board p

def Valid (s : State) (E : List View) := ∀ e∈E, Sound s e

def pool (E : List View) := unique (E.flatMap (fun e => e.sites))

def count (e : View) (C : Hue) := (part C e.sites).length

def capacity (E : List View) (C : Hue) := (part C (pool E)).length

def bit (s : State) (e : View) (C : Hue) (j i : Nat) :=
  if 0<j ∧ j≤count e C then
    pulse e.time (phase s C) (height s e.time (part C e.sites) j) i
  else 0

def mask (s : State) (E : List View) (C : Hue) (j i : Nat) :=
  E.foldr (fun e x => max (bit s e C j i) x) 0

variable {s : State} {E F : List View} {e : View} {p : Point} {C : Hue} {i j : Nat}

theorem cons : Valid s (e::E) ↔ Sound s e ∧ Valid s E := by
  simp [Valid]

theorem append : Valid s (E++F) ↔ Valid s E ∧ Valid s F := by
  constructor
  · intro h
    exact ⟨fun e he => h _ (List.mem_append.mpr (Or.inl he)),
      fun e he => h _ (List.mem_append.mpr (Or.inr he))⟩
  rintro ⟨hE,hF⟩ e he
  exact (List.mem_append.mp he).elim (hE e) (hF e)

theorem single : Valid s [e] ↔ Sound s e := by
  simp [Valid]

theorem member : p∈pool E ↔ ∃ e∈E, p∈e.sites := by
  rw [pool,mem_unique,List.mem_flatMap]

theorem nodup (E : List View) : (pool E).Nodup := nodup_unique _

theorem inside (he : e∈E) (C : Hue) : part C e.sites⊆part C (pool E) := by
  intro p hp
  obtain ⟨hx,hc⟩ := List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨member.mpr ⟨e,he,hx⟩,hc⟩

theorem fits (h : Valid s E) (he : e∈E) (C : Hue) :
    count e C≤capacity E C := by
  have hd : (part C e.sites).Nodup := (h e he).1.filter _
  exact hd.length_le_of_subset (inside he C)

theorem bit_one :
    bit s e C j i=1 ↔ 0<j ∧ j≤count e C ∧
      let h := height s e.time (part C e.sites) j
      left e.time (phase s C) h≤i ∧ i<right e.time (phase s C) h := by
  unfold bit pulse
  dsimp only
  split
  · split <;> omega
  omega

theorem unit_bit (s : State) (e : View) (C : Hue) (j i : Nat) :
    bit s e C j i≤1 := by
  unfold bit pulse
  split
  · split <;> omega
  omega

theorem binary (s : State) (E : List View) (C : Hue) (j i : Nat) :
    mask s E C j i≤1 := by
  induction E with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    change max (bit s e C j i) (mask s E C j i)≤1
    have := unit_bit s e C j i
    omega

theorem mask_one :
    mask s E C j i=1 ↔ ∃ e∈E, bit s e C j i=1 := by
  induction E with
  | nil => simp [mask]
  | cons e E ih =>
    change max (bit s e C j i) (mask s E C j i)=1 ↔ _
    have := unit_bit s e C j i
    have := binary s E C j i
    rw [show (∃ u∈e::E,bit s u C j i=1) ↔
      bit s e C j i=1 ∨ ∃ u∈E,bit s u C j i=1 by simp,←ih]
    omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion

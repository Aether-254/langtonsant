import BasinFloodCount

/-!
# Descending the slab without charging a pair twice

The left endpoint requires its own one-column bound. Else each
descent is by one at cost one, by two at cost two, or by two
at cost eight while the charge potential falls by at least six.
-/
namespace LangtonsAnt.Basin.Flood
open Grid Cone Cone.Shelf

variable {s : State} {N : Nat} {A B x t y z : Int} {W : List Int} {q : Bool}

theorem Slab.debit (h : Slab s N A B W) (tab : Closed 8 q)
    (hl : A≤t-1) (hr : t≤B) (hz : Sample s N q t z)
    (hn : ∀ a, Sample s N q (t-1) a → z+2≤a) :
    (∃ a, Sample s N q (t-2) a ∧ a+due W (t-2)≤z+2+due W t) ∧
    (∀ b, Sample s N q (t-1) b → b+due W (t-2)≤z+11+due W t) := by
  have h₀ := h.west
  have h₁ := h.target
  have hc : Clear s (t-1) := fun p hp => h.white _ (by omega)
  have hs : s.pos.1<t-1 := by omega
  have he : t+12≤(run s N).pos.1 := by omega
  have hw := h.cap (t-1) hl (by omega)
  by_cases hg : Shelf.Gap s N t
  · have hd := h.bad (by omega) hr hg
    have ht := h.cap t (by omega) (by omega)
    obtain ⟨a,ha,ha'⟩ := drop hs hc he ht hz (by intro h;have := hn _ h;omega)
    refine ⟨⟨a,ha,by omega⟩,?_⟩
    have hf : Wharf.Clear s N t := fun _ _ hx _ _ => hc _ (by dsimp;omega)
    obtain ⟨c,hc,hc'⟩ := Wharf.previous (by omega) (by omega) hf ht hz
    intro b hb
    have := hw.signed hc hb
    omega
  have hd := due_mono W (by omega : t-2≤t)
  obtain ⟨ha,hb⟩ := flat hs hc he tab hz hn hg
  refine ⟨⟨_,ha,by omega⟩,?_⟩
  intro b hu
  have := hw.signed hb hu
  omega

theorem Slab.slope (h : Slab s N A B W) (tab : Closed 8 q)
    (hx : A≤x) (hu : x≤t) (hr : t≤B) (hy : Sample s N q x y)
    (hz : Sample s N q t z) : x+y+due W (x-1)≤t+z+10+due W t := by
  generalize he : (t-x).toNat=n
  induction n using Nat.strongRecOn generalizing t z with
  | ind n ih =>
    by_cases hh : x=t
    · subst t
      have := (h.cap x hx (by omega)).signed hz hy
      have := due_mono W (by omega : x-1≤x)
      omega
    by_cases hm : ∃ a, Sample s N q (t-1) a ∧ a≤z+1
    · obtain ⟨a,ha,ha'⟩ := hm
      have := ih (t-1-x).toNat (by omega) (by omega : x≤t-1) (by omega) ha rfl
      have := due_mono W (by omega : t-1≤t)
      omega
    have hn (a) (ha : Sample s N q (t-1) a) : z+2≤a :=
      Int.le_of_not_gt fun hh => hm ⟨a,ha,by omega⟩
    obtain ⟨⟨a,ha,h₁⟩,h₂⟩ := h.debit tab (by omega) hr hz hn
    by_cases heq : x=t-1
    · rw [heq] at hy
      have := h₂ _ hy
      have := due_mono W (by omega : x-1≤t-2)
      omega
    have := ih (t-2-x).toNat (by omega) (by omega : x≤t-2) (by omega) ha rfl
    omega

end LangtonsAnt.Basin.Flood

import BasinDuoPair

/-!
# The canonical matching

Each diameter-nine column chooses exactly one adjacent partner.
Uniqueness concerns the parity-selected side, not the number of
adjacent columns that happen to contain both extreme heights.
A pair far enough inside the slab shares a single smaller anchor.
-/
namespace LangtonsAnt.Basin.Duo
open Grid Flood

def Left (s : State) (N : Nat) (c : Int) :=
  ∃ y, Ends s N c y ∧ mate s c y=c-1

noncomputable def anchor (s : State) (N : Nat) (c : Int) : Int := by
  classical
  exact if Left s N c then c-1 else c

variable {s : State} {N : Nat} {c t y z : Int} {q : Bool}

theorem Ends.anchor_left (h : Ends s N c y) (hm : mate s c y=c-1) :
    anchor s N c=c-1 := by
  unfold anchor
  exact ite_eq_left (show Left s N c from ⟨_,h,hm⟩)

theorem Ends.anchor_right (h : Ends s N c y) (hw : Wharf.Slim s N c 9)
    (hm : mate s c y=c+1) : anchor s N c=c := by
  unfold anchor
  apply ite_eq_right
  rintro ⟨z,hz,hz'⟩
  have := h.partner_unique hz hw
  omega

theorem Ends.aligned (h : Ends s N c y) (hw : Wharf.Slim s N c 9)
    (h' : Ends s N (mate s c y) y) (hw' : Wharf.Slim s N (mate s c y) 9) :
    anchor s N c=min c (mate s c y) ∧ anchor s N (mate s c y)=anchor s N c := by
  have h₀ := involution s c y
  rcases mate_side s c y with hr|hl
  · have := h.anchor_right hw hr
    have := h'.anchor_left (by omega)
    omega
  have := h.anchor_left hl
  have := h'.anchor_right hw' (by omega)
  omega

theorem Ends.near (h : Ends s N t y) (hw : Wharf.Slim s N t 9)
    (hz : Cone.Shelf.Sample s N q t z) (hp : Ends s N (t-1) y) :
    ∃ a, Cone.Shelf.Sample s N q (t-1) a ∧ a≤z := by
  cases q
  · have hu : y+9≤z+9 := hw hz h.2
    exact ⟨y,hp.1,by omega⟩
  have hu : -z≤y+9 := hw h.1 hz
  exact ⟨-(y+9),by simpa [Cone.Shelf.Sample,sign] using hp.2,by omega⟩

theorem Ends.billable (h : Ends s N c y) (hl : t≤c) (hw : Wharf.Slim s N t 9)
    (hz : Cone.Shelf.Sample s N q t z) (h' : Ends s N (mate s c y) y)
    (hn : ∀ a, Cone.Shelf.Sample s N q (t-1) a → z+2≤a) :
    t≤mate s c y := by
  rcases mate_side s c y with hr|hh
  · omega
  by_cases ht : t=c
  · subst c
    rw [hh] at h'
    obtain ⟨a,ha,ha'⟩ := h.near hw hz h'
    have := hn _ ha
    omega
  omega

end LangtonsAnt.Basin.Duo

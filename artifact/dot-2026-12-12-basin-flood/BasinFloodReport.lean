import BasinFloodSlope

/-!
# A finite excess forces distinct exact nine-columns

Only the queries in the slab need be initially white in the
first-arrival statement. All witnesses are strictly before that
arrival. Neither endpoint of the slope estimate must be the earlier
query. A gap can be used in at most twelve endpoint windows, even
at a truncated boundary.
-/
namespace LangtonsAnt.Basin.Flood
open Grid Cone

def Fan (s : State) (N : Nat) (A B : Int) (W : List Int) :=
  ∀ ⦃x y t z⦄, A≤x → x≤t → t≤B → Hit s N x y → Hit s N t z →
    ((y-z).natAbs:Int)+due W (x-1)≤t-x+10+due W t

variable {s : State} {N : Nat} {A B x t y z : Int} {W : List Int}

theorem Fan.total (h : Fan s N A B W) (hx : A≤x) (hu : x≤t) (hr : t≤B)
    (hy : Hit s N x y) (hz : Hit s N t z) :
    ((y-z).natAbs:Int)≤t-x+10+36*W.length := by
  have := h hx hu hr hy hz
  have := due_bounds W t
  have := due_bounds W (x-1)
  omega

theorem Slab.fan (h : Slab s N A B W) (tab : Checked) : Fan s N A B W := by
  intro x y t z hx hu hr hy hz
  have h₁ := h.slope (tab false) hx hu hr (y:=y) (z:=z) hy hz
  have h₂ := h.slope (tab true) hx hu hr (y:=-y) (z:=-z)
    (by simpa [Shelf.Sample,sign] using hy) (by simpa [Shelf.Sample,sign] using hz)
  omega

theorem transfer (hs : s.pos.1<A) (hc : Shelf.Fresh s N A)
    (he : B+12≤(run s N).pos.1) (hw : Limit s N A B) (hl : Roster s N A B W) :
    Slab (Spray.Erased s A) N A B W := by
  refine ⟨hs,Spray.clean _ _,by rwa [←hc.same N (Nat.le_refl _)],?_,?_⟩
  · rintro c h₀ h₁ y z ⟨i,hi,hp⟩ ⟨j,hj,hr⟩
    exact hw c h₀ h₁ ⟨i,hi,(hc.same i (by omega)).trans hp⟩
      ⟨j,hj,(hc.same j (by omega)).trans hr⟩
  rintro c h₀ h₁ ⟨i,j,hi,hj,h⟩
  exact (hl.2 _).mpr ⟨h₀,h₁,i,j,hi,hj,by rw [hc.same i (by omega),hc.same j (by omega)];exact h⟩

theorem fan (tab : Checked) (hs : s.pos.1<A) (hc : Shelf.Fresh s N A)
    (he : B+12≤(run s N).pos.1) (hw : Limit s N A B) (hl : Roster s N A B W) :
    Fan s N A B W := by
  intro x y t z hx hu hr hy hz
  exact (transfer hs hc he hw hl).fan tab hx hu hr (hc.copy hy) (hc.copy hz)

theorem first_fan (tab : Checked) (hs : s.pos.1<A) (he : Spray.First s (B+12) N)
    (hc : ∀ i, i<N → A≤(run s i).pos.1 → (run s i).pos.1<B+12 →
      s.board (run s i).pos=false) (hw : Limit s N A B) :
    ∃ W, Roster s N A B W ∧ Fan s N A B W := by
  obtain ⟨W,hl⟩ := roster s N A B
  exact ⟨W,hl,fan tab hs (fun i hi hx => hc i hi hx (he.2 i hi))
    (Int.le_of_eq he.1.symm) hw hl⟩

theorem density (tab : Checked) (hs : s.pos.1<x) (he : Spray.First s (t+12) N)
    (hc : ∀ i, i<N → x≤(run s i).pos.1 → (run s i).pos.1<t+12 →
      s.board (run s i).pos=false) (hw : Limit s N x t)
    (hu : x≤t) (hy : Hit s N x y) (hz : Hit s N t z) :
    ∃ W, Roster s N x t W ∧ ((y-z).natAbs:Int)≤t-x+10+36*W.length := by
  obtain ⟨W,hl,hf⟩ := first_fan tab hs he hc hw
  exact ⟨W,hl,hf.total (Int.le_refl _) hu (Int.le_refl _) hy hz⟩

end LangtonsAnt.Basin.Flood

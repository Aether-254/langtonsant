import BasinDuoSlope
import BasinDuoRelation

/-!
# Eighteen per exact nine-column, with no boundary surcharge

This is the first-arrival version of the finite excess bound. The
roster is exactly the one used by Flood. A same-height matched pair
can pay at most thirty-six units in total. Both the slope endpoints
and the extreme-height witnesses are actual queries strictly before N.
-/
namespace LangtonsAnt.Basin.Duo
open Grid Cone Flood

def Bound (s : State) (N : Nat) (A B : Int) (W : List Int) :=
  ∀ ⦃x y t z⦄, A≤x → x≤t → t≤B → Hit s N x y → Hit s N t z →
    ((y-z).natAbs:Int)≤t-x+10+18*W.length

variable {s : State} {N : Nat} {A B x t y z : Int} {W : List Int}

theorem signed (h : Slab s N A B W) (he : Spray.First s (B+12) N)
    (tab : Checked) (hx : A≤x) (hu : x≤t) (hr : t≤B)
    (hy : Hit s N x y) (hz : Hit s N t z) :
    ((y-z).natAbs:Int)+fund s N W (x-1)/2≤t-x+10+fund s N W t/2 := by
  have h₁ := slope h he (tab false) hx hu hr (y:=y) (z:=z) hy hz
  have h₂ := slope h he (tab true) hx hu hr (y:=-y) (z:=-z)
    (by simpa [Shelf.Sample,sign] using hy) (by simpa [Shelf.Sample,sign] using hz)
  omega

theorem full (h : Slab s N A B W) (he : Spray.First s (B+12) N)
    (tab : Checked) : Bound s N A B W := by
  intro x y t z hx hu hr hy hz
  have := signed h he tab hx hu hr hy hz
  have := fund_bounds s N W t
  have := fund_bounds s N W (x-1)
  omega

theorem bound (tab : Checked) (hs : s.pos.1<A) (hc : Shelf.Fresh s N A)
    (he : Spray.First s (B+12) N) (hw : Limit s N A B) (hl : Roster s N A B W) :
    Bound s N A B W := by
  have he' : Spray.First (Spray.Erased s A) (B+12) N := by
    refine ⟨by rw [←hc.same N (Nat.le_refl _)];exact he.1,?_⟩
    intro i hi
    rw [←hc.same i (by omega)]
    exact he.2 i hi
  intro x y t z hx hu hr hy hz
  exact full (transfer hs hc (Int.le_of_eq he.1.symm) hw hl) he' tab
    hx hu hr (hc.copy hy) (hc.copy hz)

theorem first_fan (tab : Checked) (hs : s.pos.1<A) (he : Spray.First s (B+12) N)
    (hc : ∀ i, i<N → A≤(run s i).pos.1 → (run s i).pos.1<B+12 →
      s.board (run s i).pos=false) (hw : Limit s N A B) :
    ∃ W, Roster s N A B W ∧ Bound s N A B W := by
  obtain ⟨W,hl⟩ := roster s N A B
  exact ⟨W,hl,bound tab hs (fun i hi hx => hc i hi hx (he.2 i hi)) he hw hl⟩

theorem density (tab : Checked) (hs : s.pos.1<x) (he : Spray.First s (t+12) N)
    (hc : ∀ i, i<N → x≤(run s i).pos.1 → (run s i).pos.1<t+12 →
      s.board (run s i).pos=false) (hw : Limit s N x t)
    (hu : x≤t) (hy : Hit s N x y) (hz : Hit s N t z) :
    ∃ W, Roster s N x t W ∧ ((y-z).natAbs:Int)≤t-x+10+18*W.length := by
  obtain ⟨W,hl,hf⟩ := first_fan tab hs he hc hw
  exact ⟨W,hl,hf (Int.le_refl _) hu (Int.le_refl _) hy hz⟩

end LangtonsAnt.Basin.Duo

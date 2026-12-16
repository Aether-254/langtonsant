import BasinShelfRecord
import BasinShelfSlope

/-!
# Finite Lipschitz-or-gap principle

This dichotomy has no finite-support, speed, heading, or future
trajectory hypothesis. It uses the two original cone certificates
as explicit premises. The first-window version assumes initial
whiteness only at queried sites of the indicated strip.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid Spray

def Fan (s : State) (N : Nat) (A B : Int) :=
  ∀ ⦃x y t z⦄, A≤x → x≤t → t≤B → Hit s N x y → Hit s N t z →
    ((y-z).natAbs:Int)≤t-x+8

variable {s : State} {N : Nat} {A B x y t z : Int}

theorem Band.fan (h : Band s N A B) (tab : Checked) : Fan s N A B := by
  intro x y t z hx hu hr hy hz
  have h₀ := h.slope (tab false) hx hu hr (y:=y) (z:=z) hy hz
  have h₁ := h.slope (tab true) hx hu hr (y:= -y) (z:= -z)
    (by simpa [Sample,sign] using hy) (by simpa [Sample,sign] using hz)
  omega

theorem Fresh.band (hc : Fresh s N A) (hs : s.pos.1<A)
    (he : B+12≤(run s N).pos.1) (hn : ¬BandGap s N A B) :
    Band (Spray.Erased s A) N A B := by
  refine ⟨hs,clean _ _,by rwa [←hc.same N (Nat.le_refl _)],?_⟩
  rintro ⟨i,j,hi,hj,h⟩
  exact hn ⟨i,j,hi,hj,by rw [hc.same i (by omega),hc.same j (by omega)];exact h⟩

theorem Fresh.copy (hc : Fresh s N A) (hp : Hit s N x y) :
    Hit (Spray.Erased s A) N x y := by
  obtain ⟨i,hi,hp⟩ := hp
  exact ⟨i,hi,(hc.same i (by omega)).symm.trans hp⟩

theorem fan_or_gap (tab : Checked) (hs : s.pos.1<A) (he : B+12≤(run s N).pos.1)
    (hc : Fresh s N A) : Fan s N A B ∨ BandGap s N A B := by
  by_cases hg : BandGap s N A B
  · exact .inr hg
  left
  intro x y t z hx hu hr hy hz
  exact (hc.band hs he hg).fan tab hx hu hr (hc.copy hy) (hc.copy hz)

theorem first_fan (tab : Checked) (hs : s.pos.1<A) (he : First s (B+12) N)
    (hc : ∀ i, i<N → A≤(run s i).pos.1 → (run s i).pos.1<B+12 →
      s.board (run s i).pos=false) : Fan s N A B ∨ BandGap s N A B :=
  fan_or_gap tab hs (Int.le_of_eq he.1.symm) (fun i hi hx => hc i hi hx (he.2 i hi))

theorem excess (tab : Checked) (hs : s.pos.1<x) (he : First s (t+12) N)
    (hc : ∀ i, i<N → x≤(run s i).pos.1 → (run s i).pos.1<t+12 →
      s.board (run s i).pos=false) (hu : x≤t) (hy : Hit s N x y)
    (hz : Hit s N t z) (hh : t-x+8<((y-z).natAbs:Int)) : BandGap s N x t := by
  rcases first_fan tab hs he hc with hf|hg
  · exact False.elim (Int.not_lt.mpr (hf (Int.le_refl _) hu (Int.le_refl _) hy hz) hh)
  exact hg

end LangtonsAnt.Basin.Cone.Shelf

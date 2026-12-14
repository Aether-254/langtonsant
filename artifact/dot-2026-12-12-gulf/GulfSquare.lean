import GulfReturn
import HarborDraw
import ShoreSquare

/-! # Short return tests on either the five- or six-slot alphabet -/
namespace LangtonsAnt.OddTransit
open TwoCellDiagonal Light

namespace Spark.Scene
open Node
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)
variable {x y z u : Node}

include hk

theorem gulf_square (h : A.link x y) (g : A.link y z) (k : A.link z u)
    (he : high A.z y ≠ high A.z z) : lit A.z (x,y) ≠ lit A.z (z,u) := by
  obtain ⟨hl,hs⟩ := A.projection hk h
  obtain ⟨gl,gs⟩ := A.projection hk g
  have hd := Int.dvd_add hl gl
  simp only [meter] at hd hs gs
  have hu : Light.lane P r (A.phase x) = Light.lane P r (A.phase z) := by
    symm
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.dvd_iff_emod_eq_zero.mp
    obtain ⟨j,hj⟩ := hd
    refine ⟨j,?_⟩
    cases e : high A.z y <;> cases f : high A.z z <;>
      simp [dx,e,f] at hj he <;> omega
  have eq : score P r (A.phase x)+4*(wordDrift P r).1 = score P r (A.phase z) := by
    cases e : high A.z y <;> cases f : high A.z z <;>
      simp [dx,e,f] at hs gs he <;> omega
  have hm : Light.lane P r (A.middle x) = Light.lane P r (A.middle z) :=
    (Light.lane_vertical (A.lt x) (A.out_axis x)).trans
      (hu.trans (Light.lane_vertical (A.lt z) (A.out_axis z)).symm)
  have hc := Gulf.switch_color A.word A.zero (by omega) (A.middle_lt x) (A.middle_lt z)
    (((A.into x).mp h.1).trans ((A.into z).mp k.1).symm) hm (by
      rw [A.gap_score,A.gap_score];omega)
  rw [A.color h,A.color k]
  simp [hc]

theorem gulf_returns (h : A.link b V) (g : A.link d C) : False := by
  have h₁ := (A.projection hk h).2
  have h₂ := (A.projection hk g).2
  simp [meter,dx,high] at h₁ h₂
  exact Gulf.incompatible A.word A.zero (by omega) (A.lt b) (A.lt C) (A.lt d) (A.lt V)
    (A.white_pre (x:=b) (by decide) (by decide))
    (A.white_pre (x:=d) (by decide) (by decide)) h₁ (by omega)

end Spark.Scene

namespace Comet.Scene
open Node
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (A : Scene P r t) (hk : 2 ≤ (wordDrift P r).1)
variable {x y z u : Node}

include hk

theorem gulf_square (h : A.link x y) (g : A.link y z) (k : A.link z u)
    (he : high A.z y ≠ high A.z z) : lit A.z (x,y) ≠ lit A.z (z,u) := by
  obtain ⟨hl,hs⟩ := A.projection hk h
  obtain ⟨gl,gs⟩ := A.projection hk g
  have hd := Int.dvd_add hl gl
  simp only [meter] at hd hs gs
  have hu : Light.lane P r (A.phase x) = Light.lane P r (A.phase z) := by
    symm
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.dvd_iff_emod_eq_zero.mp
    obtain ⟨j,hj⟩ := hd
    refine ⟨j,?_⟩
    cases e : high A.z y <;> cases f : high A.z z <;>
      simp [dx,e,f] at hj he <;> omega
  have eq : score P r (A.phase x)+4*(wordDrift P r).1 = score P r (A.phase z) := by
    cases e : high A.z y <;> cases f : high A.z z <;>
      simp [dx,e,f] at hs gs he <;> omega
  have hm : Light.lane P r (A.middle x) = Light.lane P r (A.middle z) :=
    (Light.lane_vertical (A.lt x) (A.out_axis x)).trans
      (hu.trans (Light.lane_vertical (A.lt z) (A.out_axis z)).symm)
  have hc := Gulf.switch_color A.word A.zero (by omega) (A.middle_lt x) (A.middle_lt z)
    (((A.into x).mp h.1).trans ((A.into z).mp k.1).symm) hm (by
      rw [A.gap_score,A.gap_score];omega)
  rw [A.color h,A.color k]
  simp [hc]

theorem gulf_returns (h : A.link b V) (g : A.link d C) : False := by
  have h₁ := (A.projection hk h).2
  have h₂ := (A.projection hk g).2
  simp [meter,dx,high] at h₁ h₂
  exact Gulf.incompatible A.word A.zero (by omega) (A.lt b) (A.lt C) (A.lt d) (A.lt V)
    (A.white_pre (x:=b) (by decide) (by decide))
    (A.white_pre (x:=d) (by decide) (by decide)) h₁ (by omega)

end Comet.Scene

end LangtonsAnt.OddTransit

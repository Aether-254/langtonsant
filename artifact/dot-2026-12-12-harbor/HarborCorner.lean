import HarborDraw
import ShoreReturn

/-!
# Closing the two remaining directed diagrams

In the first diagram two steps in the seam return to the same
middle class at the least possible gap, but both middle reads
would be black. In the second the two predecessor gaps cost
sixteen units, while their two links supply only eight in total.
-/
namespace LangtonsAnt.OddTransit.Spark.Scene
open TwoCellDiagonal Node
open Light (lane score)
variable {P : Nat} {r : Nat → Bool} {t : Int}
variable (A : Scene P r t) (hd : wordDrift P r = (2,-2))

include hd

theorem one_turn (hz : A.z=false)
    (h : A.link zeta b) (g : A.link b c) (k : A.link c V) : False := by
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  obtain ⟨hl,hs⟩ := A.projection hk h
  obtain ⟨gl,gs⟩ := A.projection hk g
  simp only [meter,dx,high,hd,↓reduceIte,Bool.false_eq_true] at hl hs gl gs
  have eq : score P r (A.phase zeta)+8 = score P r (A.phase c) := by omega
  have he : lane P r (A.phase zeta) = lane P r (A.phase c) := by
    simp only [Light.lane,hd];omega
  have hm : lane P r (A.middle zeta) = lane P r (A.middle c) :=
    (Light.lane_vertical (A.lt zeta) (A.out_axis zeta)).trans
      (he.trans (Light.lane_vertical (A.lt c) (A.out_axis c)).symm)
  have hc := Shore.switch_color A.word hd (A.middle_lt zeta) (A.middle_lt c)
    (((A.into zeta).mp h.1).trans ((A.into c).mp k.1).symm) hm (by
      rw [A.gap_score,A.gap_score];omega)
  have h₁ := A.color h
  have h₂ := A.color k
  simp [lit,high,hz] at h₁ h₂
  simp_all

theorem both_returns (h : A.link b V) (g : A.link d C) : False := by
  have hk : 2 ≤ (wordDrift P r).1 := by rw [hd];exact Int.le_refl _
  have h₁ := (A.projection hk h).2
  have h₂ := (A.projection hk g).2
  simp only [meter,dx,high,hd,↓reduceIte,Bool.false_eq_true] at h₁ h₂
  have b₀ := A.white_pre (x:=b) (by decide) (by decide)
  have d₀ := A.white_pre (x:=d) (by decide) (by decide)
  simp only [mate] at b₀ d₀
  have bg := Shore.score_gap A.word hd (A.lt b) (A.lt C) b₀.1 (by rw [← b₀.2];omega)
  have dg := Shore.score_gap A.word hd (A.lt d) (A.lt V) d₀.1 (by rw [← d₀.2];omega)
  omega

theorem directed {l u : List Node} (hz : A.z=false) (g : A.flow.Draw l u)
    (hp : Harbor.pattern l u) : False := by
  rcases hp with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩
  · exact A.one_turn hd hz (g.sound h₁) (g.sound h₂) (g.sound h₃)
  · exact A.both_returns hd (g.sound h₁) (g.sound h₂)

end LangtonsAnt.OddTransit.Spark.Scene

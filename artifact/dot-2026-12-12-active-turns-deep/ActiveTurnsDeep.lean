import ActiveSpiralFive

/-!
# The exact-price blocks E and F as pose transformations

E = AAB, F = AAABAB. The first three pairs and a skip in F
reach the first position of its fourth pair, at lag 11.
-/
namespace LangtonsAnt.Bilateral.Active.TurnsDeep
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive

variable {s : State} {v : Point} {b t J P : Nat}

def shortMove (x : Point × Direction) := skipMove (pairMove (pairMove x))

def middle (x : Point × Direction) := skipMove (pairMove (pairMove (pairMove x)))

def longMove (x : Point × Direction) := skipMove (pairMove (middle x))

def stride (p : Point) (d : Direction) := move (move p d) d

theorem short_form (p : Point) (d : Direction) :
    shortMove (p,d)=(stride (stride p d.right.right) d.right.right,d.right.right) := by
  cases d <;> apply Prod.ext <;>
    simp [shortMove,stride,pairMove,skipMove,Spiral.route,move,Direction.right] <;>
    omega

theorem long_form (p : Point) (d : Direction) :
    longMove (p,d)=(stride p d,d) := by
  cases d <;> apply Prod.ext <;>
    simp [longMove,middle,stride,pairMove,skipMove,Spiral.route,move,Direction.right] <;>
    omega

end LangtonsAnt.Bilateral.Active.TurnsDeep

/-!
# Three algebraic contacts

The first two contacts hit the starting point. The last meets
the internal point at lag 11 instead.
-/
namespace LangtonsAnt.Bilateral.Active.TurnsDeep
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive

variable {s : State} {v : Point} {b t J P : Nat}

theorem twice (x : Point × Direction) : (shortMove (shortMove x)).1=x.1 := by
  obtain ⟨p,d⟩ := x
  rw [short_form,short_form]
  cases d <;> apply Prod.ext <;> simp [stride,move,Direction.right] <;> omega

theorem chase (x : Point × Direction) :
    tip (pairMove (pairMove (longMove x)))=x.1 := by
  obtain ⟨p,d⟩ := x
  rw [long_form]
  cases d <;> apply Prod.ext <;>
    simp [tip,stride,pairMove,Spiral.route,move,Direction.right] <;> omega

theorem cross (x : Point × Direction) :
    (pairMove (shortMove (longMove x))).1=(middle x).1 := by
  obtain ⟨p,d⟩ := x
  rw [long_form,short_form]
  cases d <;> apply Prod.ext <;>
    simp [middle,stride,pairMove,skipMove,Spiral.route,move,Direction.right] <;> omega

end LangtonsAnt.Bilateral.Active.TurnsDeep

/-!
# Align the symbolic transformations with actual clock times
-/
namespace LangtonsAnt.Bilateral.Active.TurnsDeep
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive

variable {s : State} {v : Point} {b t J P : Nat}

theorem short_at (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Eight s J b) (ht : b+8=t) : view s t=shortMove (view s b) := by
  obtain ⟨h₀,h₁,h₂⟩ := he
  subst t
  rw [Turns.skip h (translates hg hp) h₂ (show b+6+2=b+8 by omega),
    advance h hg hp h₁ (show b+3+3=b+6 by omega),
    advance h hg hp h₀ rfl]
  rfl

theorem middle_at (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Sixteen s J b) : view s (b+11)=middle (view s b) := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := he
  rw [Turns.skip h (translates hg hp) h₃ (show b+9+2=b+11 by omega),
    advance h hg hp h₂ (show b+6+3=b+9 by omega),
    advance h hg hp h₁ (show b+3+3=b+6 by omega),
    advance h hg hp h₀ rfl]
  rfl

theorem long_at (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (ht : b+16=t) : view s t=longMove (view s b) := by
  obtain ⟨h₄,h₅⟩ := hf.2.2.2.2
  subst t
  rw [Turns.skip h (translates hg hp) h₅ (show b+14+2=b+16 by omega),
    advance h hg hp h₄ (show b+11+3=b+14 by omega),
    middle_at h hg hp hf]
  rfl

end LangtonsAnt.Bilateral.Active.TurnsDeep

/-!
# Terminal first whites prohibit EE, FAAA, and FEA
-/
namespace LangtonsAnt.Bilateral.Active.TurnsDeep
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive

variable {s : State} {v : Point} {b t J P : Nat}

theorem noEE (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Eight s J b) (he' : Eight s J (b+8)) : False := by
  apply never h (translates hg hp) he.1 (by omega : b<b+16)
  rw [short_at h hg hp he' (show b+8+8=b+16 by omega),
    short_at h hg hp he rfl,twice]

theorem noFAAA (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (h₁ : Duo s J (b+16)) (h₂ : Duo s J (b+19))
    (h₃ : Duo s J (b+22)) : False := by
  apply never h (translates hg hp) hf.1 (by omega : b<b+24)
  rw [corner_at h hg hp h₃ (show b+22+2=b+24 by omega),
    advance h hg hp h₂ (show b+19+3=b+22 by omega),
    advance h hg hp h₁ (show b+16+3=b+19 by omega),
    long_at h hg hp hf rfl,chase]

theorem noFEA (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (he : Eight s J (b+16))
    (ha : Duo s J (b+24)) : False := by
  apply never h (translates hg hp) hf.2.2.2.2.1 (by omega : b+11<b+27)
  rw [advance h hg hp ha (show b+24+3=b+27 by omega),
    short_at h hg hp he (show b+16+8=b+24 by omega),
    long_at h hg hp hf rfl,middle_at h hg hp hf,cross]

end LangtonsAnt.Bilateral.Active.TurnsDeep

/-!
# The next low after FE must be isolated
-/
namespace LangtonsAnt.Bilateral.Active.TurnsDeep
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive

variable {s : State} {v : Point} {b t J P : Nat}

theorem isolated (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (he : Eight s J (b+16)) : Solo s J (b+24) :=
  SpiralFive.either he.2.2.2 (noFEA h hg hp hf he)

theorem noFF (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (hf' : Sixteen s J (b+16)) : False :=
  noFAAA h hg hp hf hf'.1 hf'.2.1 hf'.2.2.1

end LangtonsAnt.Bilateral.Active.TurnsDeep

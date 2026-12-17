import ActiveSpiralRate

/-!
# A thirteen-step gate and a forced white move

G = AAABB uses a true next low after each B. Only that hypothesis
allows both isolated departures to be treated as WB.
-/
namespace LangtonsAnt.Bilateral.Active.TurnsBridge
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {b t J P : Nat}

def Gate (s : State) (J b : Nat) :=
  Duo s J b ∧ Duo s J (b+3) ∧ Duo s J (b+6) ∧ Skip s J (b+9) ∧
    Skip s J (b+11)

def gateMove (x : Point × Direction) := skipMove (middle x)

def whiteMove (x : Point × Direction) := move x.1 x.2.right

theorem gate_form (p : Point) (d : Direction) :
    gateMove (p,d)=(move (stride p d.left) d.left,d.left) := by
  cases d <;> apply Prod.ext <;>
    simp [gateMove,middle,stride,pairMove,skipMove,Spiral.route,move,
      Direction.right,Direction.left] <;> omega

theorem white_at (h : Minimal J) (ht : Translates s 0)
    (hl : low s J b) (he : b+1=t) : (view s t).1=whiteMove (view s b) := by
  subst t
  exact (turn_right (pale h (run_translates ht b) hl)).1

end LangtonsAnt.Bilateral.Active.TurnsBridge

/-!
# Contacts with an initial or internal first white

Each identity holds in all four starting frames.
-/
namespace LangtonsAnt.Bilateral.Active.TurnsBridge
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {b t J P : Nat}

theorem afterFA (x : Point × Direction) :
    tip (skipMove (pairMove (longMove x)))=(pairMove x).1 := by
  obtain ⟨p,d⟩ := x
  rw [long_form]
  cases d <;> apply Prod.ext <;>
    simp [tip,stride,pairMove,skipMove,Spiral.route,move,Direction.right] <;> omega

theorem afterG (x : Point × Direction) :
    whiteMove (pairMove (pairMove (gateMove x)))=x.1 := by
  obtain ⟨p,d⟩ := x
  rw [gate_form]
  cases d <;> apply Prod.ext <;>
    simp [whiteMove,stride,pairMove,Spiral.route,move,Direction.right,Direction.left] <;> omega

theorem afterFEB (x : Point × Direction) :
    tip (pairMove (skipMove (shortMove (longMove x))))=(middle x).1 := by
  obtain ⟨p,d⟩ := x
  rw [long_form,short_form]
  cases d <;> apply Prod.ext <;>
    simp [tip,middle,stride,pairMove,skipMove,Spiral.route,move,Direction.right] <;> omega

end LangtonsAnt.Bilateral.Active.TurnsBridge

/-!
# Transporting the gate to the actual clock
-/
namespace LangtonsAnt.Bilateral.Active.TurnsBridge
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {b t J P : Nat}

theorem gate_at (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (he : Gate s J b) : view s (b+13)=gateMove (view s b) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := he
  rw [Turns.skip h (translates hg hp) h₄ (show b+11+2=b+13 by omega),
    Turns.skip h (translates hg hp) h₃ (show b+9+2=b+11 by omega),
    advance h hg hp h₂ (show b+6+3=b+9 by omega),
    advance h hg hp h₁ (show b+3+3=b+6 by omega),
    advance h hg hp h₀ rfl]
  rfl

end LangtonsAnt.Bilateral.Active.TurnsBridge

/-!
# Three forbidden continuations

FABA meets the lag-3 site at lag 23. GAA forces a further white
move because of restart, meeting the initial site at 20. FEBAA
meets the lag-11 site at 31.
-/
namespace LangtonsAnt.Bilateral.Active.TurnsBridge
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {b t J P : Nat}

theorem noFABA (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (ha : Duo s J (b+16)) (hs : Skip s J (b+19))
    (hc : Duo s J (b+21)) : False := by
  apply never h (translates hg hp) hf.2.1 (by omega : b+3<b+23)
  rw [corner_at h hg hp hc (show b+21+2=b+23 by omega),
    Turns.skip h (translates hg hp) hs (show b+19+2=b+21 by omega),
    advance h hg hp ha (show b+16+3=b+19 by omega),
    long_at h hg hp hf rfl,advance h hg hp hf.1 rfl,afterFA]

theorem noGAA (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hh : Gate s J b) (ha : Duo s J (b+13)) (hc : Duo s J (b+16)) :
    False := by
  have hl : low s J (b+19) := restart h hg hp hc
  apply never h (translates hg hp) hh.1 (by omega : b<b+20)
  rw [white_at h (translates hg hp) hl (show b+19+1=b+20 by omega),
    advance h hg hp hc (show b+16+3=b+19 by omega),
    advance h hg hp ha (show b+13+3=b+16 by omega),
    gate_at h hg hp hh,afterG]

theorem noFEBAA (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (he : Eight s J (b+16)) (hs : Skip s J (b+24))
    (ha : Duo s J (b+26)) (hc : Duo s J (b+29)) : False := by
  apply never h (translates hg hp) hf.2.2.2.2.1 (by omega : b+11<b+31)
  rw [corner_at h hg hp hc (show b+29+2=b+31 by omega),
    advance h hg hp ha (show b+26+3=b+29 by omega),
    Turns.skip h (translates hg hp) hs (show b+24+2=b+26 by omega),
    short_at h hg hp he (show b+16+8=b+24 by omega),
    long_at h hg hp hf rfl,middle_at h hg hp hf,afterFEB]

end LangtonsAnt.Bilateral.Active.TurnsBridge

/-!
# A solo at lag nineteen need not be a skip

Either the next tested position is missing, or the solo really
is a skip and the returned low must be isolated.
-/
namespace LangtonsAnt.Bilateral.Active.TurnsBridge
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Uniform Optimum Growth Threshold Spiral Turns SpiralFive TurnsDeep

variable {s : State} {v : Point} {b t J P : Nat}

theorem fork (h : Minimal J) (hg : HighwayFrom s 0 P v) (hp : 0<P)
    (hf : Sixteen s J b) (ha : Duo s J (b+16)) (hs : Solo s J (b+19)) :
    (¬ low s J (b+21)) ∨ (Skip s J (b+19) ∧ Solo s J (b+21)) := by
  by_cases ht : low s J (b+21)
  · have hu : Skip s J (b+19) := ⟨hs,ht⟩
    exact Or.inr ⟨hu,SpiralFive.either ht (noFABA h hg hp hf ha hu)⟩
  · exact Or.inl ht

end LangtonsAnt.Bilateral.Active.TurnsBridge

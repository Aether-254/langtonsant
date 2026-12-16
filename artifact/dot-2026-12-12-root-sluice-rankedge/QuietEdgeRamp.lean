import QuietEdgeFlow

/-!
# Exact accounting for a monotone unit-speed walk

An edge either moves one unit or holds. The sum of heights
on its holding transitions measures the excess trapezoid area
above the shortest possible slope.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open Tubes (area)

def low (up : Bool) (u v : Nat) := if up then u else v
def high (up : Bool) (u v : Nat) := if up then v else u

def Slope (up : Bool) (u v : Nat) :=
  low up u v≤high up u v ∧ high up u v≤low up u v+1

def Ramp (f : Nat → Nat) (up : Bool) (a z : Nat) :=
  a≤z ∧ ∀ i, a≤i → i<z → Slope up (f i) (f (i+1))

def pause (f : Nat → Nat) (i : Nat) := if f i=f (i+1) then 1 else 0
def idle (f : Nat → Nat) (i : Nat) := f i*pause f i

variable {f : Nat → Nat} {up : Bool} {a z i : Nat}

theorem zero (f : Nat → Nat) (a : Nat) : area f a a=0 := by
  simp [area]

theorem last (f : Nat → Nat) (ha : a≤z) : area f a (z+1)=area f a z+f z := by
  rw [Tubes.append _ ha (Nat.le_succ z),RankClip.single]

theorem single (hh : Slope up (f i) (f (i+1))) :
    let x := low up (f i) (f (i+1))
    let y := high up (f i) (f (i+1))
    x+1=y+pause f i ∧ x*x+f i+f (i+1)=y*y+2*idle f i := by
  generalize hu : f i=u at hh
  generalize hv : f (i+1)=v at hh
  unfold idle pause
  rw [hu,hv]
  cases up <;> simp [Slope,low,high] at hh ⊢
  · rcases (show u=v ∨ u=v+1 by omega) with rfl|rfl <;>
      simp [Nat.mul_add,Nat.add_mul] <;> omega
  rcases (show v=u ∨ v=u+1 by omega) with rfl|rfl <;>
    simp [Nat.mul_add,Nat.add_mul] <;> omega

theorem chain (hh : Ramp f up a z) :
    let x := low up (f a) (f z)
    let y := high up (f a) (f z)
    x≤y ∧ x+(z-a)=y+area (pause f) a z ∧
      x*x+area f a z+area f (a+1) (z+1)=y*y+2*area (idle f) a z := by
  induction z with
  | zero =>
    have := hh.1
    rw [show a=0 by omega]
    cases up <;> simp [low,high,zero]
  | succ z ih =>
    have ha := hh.1
    by_cases he : a=z+1
    · rw [he]
      cases up <;> simp [low,high,zero]
    have hw : a≤z := by omega
    have ht := ih ⟨hw,fun i hi hu => hh.2 i hi (by omega)⟩
    have hs := hh.2 z hw (by omega)
    have hx := single hs
    dsimp only
    rw [last (pause f) hw,last f hw,last f (by omega : a+1≤z+1),last (idle f) hw]
    cases up <;> simp only [Slope,low,high,ite_true,Bool.false_eq_true,ite_false] at ht hs hx ⊢ <;>
      omega

end LangtonsAnt.BlackCountBound.Sluice.RankEdge

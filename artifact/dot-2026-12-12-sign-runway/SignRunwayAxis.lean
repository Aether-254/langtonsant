import SignRunwayFour

/-!
# Projection facts along a five-move path

The chosen axis b is that of the first move. The other axis is fixed
along moves one, three and five. No persistent-tail premise is used.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def proj (b : Bool) (p : Point) := if b then p.1 else p.2

def UnitStep (b : Bool) (p q : Point) :=
  proj (!b) p=proj (!b) q ∧
    (proj b q=proj b p+1 ∨ proj b q=proj b p-1)

structure Five (b : Bool) (p q r t u v : Point) : Prop where
  one : UnitStep b p q
  two : UnitStep (!b) q r
  three : UnitStep b r t
  four : UnitStep (!b) t u
  five : UnitStep b u v

theorem move_step (p : Point) (e : Direction) : UnitStep e.horizontal p (move p e) := by
  cases e <;> simp [UnitStep,proj,Direction.horizontal,move]

theorem unit (s : State) (i : Nat) :
    UnitStep (run s (i+1)).dir.horizontal (node s i) (node s (i+1)) :=
  move_step (node s i) (run s (i+1)).dir

theorem turns (s : State) (i : Nat) :
    (run s (i+1)).dir.horizontal = (!(run s i).dir.horizontal) := by
  change (turn (readColor s i) (run s i).dir).horizontal = _
  cases readColor s i <;> cases (run s i).dir <;> rfl

theorem along (s : State) (i : Nat) :
    Five (run s (i+1)).dir.horizontal (node s i) (node s (i+1))
      (node s (i+2)) (node s (i+3)) (node s (i+4)) (node s (i+5)) := by
  have h₂ := unit s (i+1)
  have h₃ := unit s (i+2)
  have h₄ := unit s (i+3)
  have h₅ := unit s (i+4)
  rw [turns s (i+1)] at h₂
  rw [turns s (i+2),turns s (i+1),Bool.not_not] at h₃
  rw [turns s (i+3),turns s (i+2),turns s (i+1),Bool.not_not] at h₄
  rw [turns s (i+4),turns s (i+3),turns s (i+2),turns s (i+1),
    Bool.not_not,Bool.not_not] at h₅
  exact ⟨unit s i,h₂,h₃,h₄,h₅⟩

variable {b' : Bool} {p' q r' t' u' v' : Point}

theorem weight_proj (b : Bool) (p : Point) :
    weight p = proj b p + proj (!b) p := by
  cases b <;> simp [proj,weight,Int.add_comm]

theorem separate (h : p≠q) (he : proj b' p=proj b' q) :
    proj (!b') p≠proj (!b') q := by
  intro hh
  apply h
  cases b' <;> simp [proj] at he hh <;> exact Prod.ext (by assumption) (by assumption)

theorem UnitStep.changes (h : UnitStep b' p q) : weight p≠weight q := by
  rw [weight_proj b' p,weight_proj b' q]
  unfold UnitStep at h
  omega

theorem UnitStep.parallel (h : UnitStep (!b') p q) : proj b' p=proj b' q := by
  have hx := h.1
  rwa [Bool.not_not] at hx

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

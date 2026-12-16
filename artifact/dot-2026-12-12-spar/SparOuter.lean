import SparBounds
import SparBlack

/-!
# No outer perch at step 32

The prescribed whites forbid the eastern perch. The western
perch's black approach requires a second east approach above it;
one more pair of white cells then contradicts the protected zone.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem right (a : Chart s) (g : Guard s) (b : Far s)
    (h : Pin s 32 (0,0) .east) : False := by
  have x : (run s 31).pos=(-1,0) := prior (i:=31) h
  have y : (run s 31).board (-1,0)=false :=
    (carry (k:=28) (by decide) x (by intro i u v;omega)).trans
      ((g.pass.protect (by decide)).trans a.a)
  have u : (run s 30).pos=(-1,-1) := (lower (i:=30) h y).1
  have v : (run s 30).board (-1,-1)=false :=
    (carry (k:=28) (by decide) u (by intro i j k;omega)).trans
      ((g.pass.protect (by decide)).trans a.b)
  have l := b.right (i:=29) h (by decide) (by decide)
  exact noWhite (i:=29) h (by omega) y v

theorem left (a : Chart s) (g : Guard s) (b : Far s)
    (h : Pin s 32 (-2,2) .east) : False := by
  have x : (run s 31).pos=(-3,2) := prior (i:=31) h
  have y : (run s 31).board (-3,2)=true :=
    (carry (k:=28) (by decide) x (by intro i u v;omega)).trans
      ((g.pass.protect (by decide)).trans a.c)
  have l := b.left (i:=29) h (by decide) (by decide)
  have d : Pin s 30 (-3,3) .east := highPin (i:=29) h (by omega) y
  have j : (run s 29).pos=(-4,3) := prior (i:=29) d
  have w : (run s 29).board (-4,3)=false :=
    (carry (k:=28) (by decide) j (by intro i u v;omega)).trans
      ((g.pass.protect (by decide)).trans a.e)
  have u : (run s 28).pos=(-4,2) := (lower (i:=28) d w).1
  have v : (run s 28).board (-4,2)=false := (g.pass.protect (by decide)).trans a.d
  apply noWhite (i:=27) d _ w v
  have z := g.pass 27 (by decide) (by decide)
  unfold Zone at z
  have m := move_into s 27
  rw [show 27+1=28 by rfl,u] at m
  cases e : (run s 28).dir <;> rw [e] at m <;>
    simp only [move,Prod.mk.injEq] at m <;> omega

theorem outer (a : Chart s) (g : Guard s) (b : Far s) (h : Anchor s 32) : False := by
  have v := h.residue
  rcases h.perch (g.trace a) (by decide) with q|q|q
  · exact right a g b ⟨q,h.face⟩
  · rw [q] at v;simp only at v;omega
  exact left a g b ⟨q,h.face⟩

#print axioms right
#print axioms left
#print axioms outer
end LangtonsAnt.Pigment.Spar

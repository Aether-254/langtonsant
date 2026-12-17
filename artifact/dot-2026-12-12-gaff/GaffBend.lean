import GaffShade

/-!
# The surviving upper approach requires two exact east visits

Both approaches to (−4,2), at 28 and 36, are east. Only
the second can ascend; the first must turn south.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Bend (s : State) : Prop where
  a : Pin s 28 (-4,2) .east
  b : Pin s 36 (-4,2) .east
  c : Pin s 37 (-4,3) .north
  d : Pin s 38 (-3,3) .east
  e : Pin s 39 (-3,2) .south
  endAt : Pin s 40 (-2,2) .east

theorem Panel.bend (a : Panel s) (r : (run s 20).board (-5,2)=false)
    (c : Quiet s) (z : Pin s 40 (-2,2) .east) : Bend s := by
  obtain ⟨k,d⟩ := Spar.upper (i:=38) z (a.dark39 c z)
  have w : Pin s 38 (-3,3) .east := by
    refine Boom.horizontal (i:=37) k (Boom.even a.reach.chart (by decide)) ?_
    intro y
    have h := c 37 (by decide)
    rw [y] at h;exact absurd h (by decide)
  have u : (run s 37).pos=(-4,3) := Spar.prior (i:=37) w
  have j : (run s 37).board (-4,3)=false := by
    refine (Spar.carry (k:=28) (by decide) u ?_).trans
      ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.e)
    intro i b l h
    have x := Mast.equal (h.trans u.symm)
    rcases (show i=29 ∨ i=33 by omega) with rfl|rfl
    · exact a.reach.up29 h
    exact a.bar33 c h
  obtain ⟨m,h⟩ := Boom.under (i:=35) w j (a.shade c z)
  exact ⟨a.bar36 r m h,m,m.next h,w,⟨Spar.prior (i:=39) z,d⟩,z⟩

#print axioms Panel.bend
end LangtonsAnt.Pigment.Gaff

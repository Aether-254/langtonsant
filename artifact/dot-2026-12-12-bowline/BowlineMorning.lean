import BowlineDusk

/-!
# Both western turns would still read white

The required index-32 crossing excludes the detour at 30
and the elevated contact at 28. The resulting two whites drive
the path upward before the next attempted pivot.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem bright34 (a : Panel s) (x : (run s 20).board (-4,0)=true)
    (y : Pin s 32 (-2,0) .east) (h : (run s 34).pos=(-3,1)) :
    (run s 34).board (-3,1)=false := by
  have p : Pin s 21 (-4,-1) .south := a.frame.p.next x
  refine (Spar.carry (k:=20) (by decide) h ?_).trans a.frame.a
  intro i l m v
  have r := Mast.equal (v.trans h.symm)
  rcases (show i=22 ∨ i=26 ∨ i=30 by omega) with rfl|rfl|rfl
  · have k := Tern.climb (run s 21) 1
    rw [←run_add,show 21+1=22 by rfl,p.atP,p.face,show tax .south=0 by rfl,v] at k
    have u := Boom.bit (run s 22).dir
    simp only at k;omega
  · exact Boom.avoid a.frame x (Boom.even a.reach.chart (by decide)) v
  exact dark30 a x y v

theorem bright36 (a : Panel s) (y : Pin s 32 (-2,0) .east)
    (h : (run s 36).pos=(-4,2)) : (run s 36).board (-4,2)=false := by
  refine (Spar.carry (k:=28) (by decide) h ?_).trans
    ((a.reach.guard.pass.protect (by decide)).trans a.reach.chart.d)
  intro i l m v
  have r := Mast.equal (v.trans h.symm)
  rcases (show i=28 ∨ i=32 by omega) with rfl|rfl
  · have k := Wake.travel (run s 30) 2
    have p := a.return30 (a.east28 v)
    rw [←run_add,show 30+2=32 by rfl,p.atP,p.face,y.atP,y.face] at k
    exact absurd k (by decide)
  rw [y.atP] at v;exact absurd v (by decide)

#print axioms bright34
#print axioms bright36
end LangtonsAnt.Pigment.Bowline

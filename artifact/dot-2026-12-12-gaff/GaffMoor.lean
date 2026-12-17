import GaffBend
import ReeveLift

/-!
# Pricing both intermediate visits to (−5,2)

The first north departure consumes a black cell below,
so the later westward approach turns north at white. These
two visits leave the cell above clear for the third one.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Moor (s : State) : Prop extends Bend s where
  high : Pin s 27 (-5,2) .north
  sink : Pin s 29 (-4,1) .south
  low : Pin s 30 (-5,1) .west
  back : Pin s 31 (-5,2) .north
  far : Pin s 32 (-6,2) .west
  out : Pin s 35 (-5,2) .north
  fresh : (run s 35).board (-5,2)=false
  lower : (run s 34).pos=(-5,1)

theorem Panel.moor (a : Panel s) (r : (run s 20).board (-5,2)=false)
    (z : Bend s) : Moor s := by
  have p : (run s 27).pos=(-5,2) := Spar.prior (i:=27) z.a
  have d : (run s 26).pos≠(-5,3) := by
    intro h
    have k := a.reach.low26
    rw [h] at k;exact absurd k (by decide)
  obtain ⟨h,m,g⟩ := Reeve.lift (i:=25) (x:=-5) (y:=1) (Boom.even a.reach.chart (by decide))
    d (by rw [show (-5:Int)+1= -4 by decide];exact a.bar25 (a.dark20 z.a)) p
  have x := a.return30 z.a
  have b : (run s 30).board (-5,1)=false :=
    (Spar.carry (k:=27) (by decide) x.atP (by intro i l n;omega)).trans (m.toggle g)
  have w : Pin s 31 (-5,2) .north := x.next b
  have j : (run s 27).board (-5,2)=false := by
    refine (Spar.carry (k:=20) (by decide) p ?_).trans r
    intro i l n e
    have q := Mast.equal (e.trans p.symm)
    exact a.left23 (by rw [←show i=23 by omega];exact e)
  have k : (run s 31).board (-5,2)=true :=
    (Spar.carry (k:=28) (by decide) w.atP (by intro i l n;omega)).trans (h.toggle j)
  have y : (run s 35).pos=(-5,2) := Spar.prior (i:=35) z.b
  have v : (run s 35).board (-5,2)=false :=
    (Spar.carry (k:=32) (by decide) y (by intro i l n;omega)).trans (w.toggle k)
  obtain ⟨l,u⟩ := Spar.lower (i:=34) z.b v
  have q : (run s 28).board (-4,2)=false :=
    (a.reach.guard.pass.protect (by decide)).trans a.reach.chart.d
  exact ⟨z,h,z.a.next q,x,w,w.next k,⟨y,u⟩,v,l⟩

#print axioms Panel.moor
end LangtonsAnt.Pigment.Gaff

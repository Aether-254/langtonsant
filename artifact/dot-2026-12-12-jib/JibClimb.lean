import JibFourteen

/-!
# Forced climb from (−5,1) to (−3,3)

The four updates from the western detour must all increase
height. They determine the two board values that will govern
the return at steps 16 and 17.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

structure Peak (s : State) : Prop where
  left : Pin s 10 (-5,1) .west
  lap : Pin s 11 (-5,2) .north
  top : Pin s 14 (-3,3) .east
  a : (run s 14).board (-4,2)=false
  b : (run s 14).board (-4,3)=true

theorem climb (p : Pin s 10 (-5,1) .west) (w : weight (run s 14).pos=0) :
    Peak s := by
  have x : (run s 10).board (-5,1)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have a : Pin s 11 (-5,0) .south := p.next h
    exact low w a (by decide) (by decide)
  have q : Pin s 11 (-5,2) .north := p.next x
  have y : (run s 11).board (-5,2)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have a : Pin s 12 (-6,2) .west := q.next h
    exact low w a (by decide) (by decide)
  have r : Pin s 12 (-4,2) .east := q.next y
  have z : (run s 12).board (-4,2)=true := by
    cases h : (run s 12).board (-4,2) with
    | true => rfl
    | false =>
      have a : Pin s 13 (-4,1) .south := r.next h
      exact False.elim (low w a (by decide) (by decide))
  have k : Pin s 13 (-4,3) .north := r.next z
  have v : (run s 13).board (-4,3)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have a : Pin s 14 (-5,3) .west := k.next h
    exact low w a (by decide) (by decide)
  exact ⟨p,q,k.next v,k.keep (r.toggle z) (by decide),k.toggle v⟩

theorem Peak.below (y : Peak s) (a : Wake.Lamps s) : Wake.Below s 14 :=
  a.retreat.2.2.walk y.left.atP (by decide)

#print axioms climb
#print axioms Peak.below
end LangtonsAnt.Pigment.Jib

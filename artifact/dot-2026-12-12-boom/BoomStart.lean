import BoomExtent
import BoomPlain
import YokeLow

/-!
# Certifying the additional starting color

After a gap of ten the earlier A₀ is clear by RUDDER.
It stays outside the next sweep and the protected zone up
through step 28. This does not follow from the three Bare
counts alone.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem base (z : Span f r t u o p) (l : u=t+10) :
    (run (viewed f.toState u r p) 20).board (0,-2)=false := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨h,w,_⟩ := Rudder.footprint z (by omega)
  have m := w 3 (.inr (by decide))
  rw [Ready,normalized] at h
  rw [normalized] at m
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  have c := (Rudder.cleared z (by omega) 0).mpr (by omega)
  have b := Skiff.white.mp ((Skiff.upper e (by decide : (0:Int)≠1)).trans c)
  have y := (Tern.shadow (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide))
    (Yard.white e.toArrival (by decide))).2.2
  rw [viewed,y];exact b

theorem extent (z : Span f r t u o p) (l : u=t+10) : Extent (viewed f.toState u r p) := by
  have a := Tern.receipt z l
  have b := Spar.guard a
  have c := Spar.receipt z (by omega)
  have x := Yoke.descend c a.up a.a
  refine ⟨c,b,arc c b (Spar.remote a.pass),?_,?_,plain a (even c (by decide)),
    (b.pass.protect (by decide)).trans (base z l)⟩
  · have y := x.limit (i:=26) (by decide);omega
  have y := x.limit (i:=28) (by decide);omega

#print axioms base
#print axioms extent
end LangtonsAnt.Pigment.Boom

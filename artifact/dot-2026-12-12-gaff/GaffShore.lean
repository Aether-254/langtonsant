import GaffPanel

/-!
# The outer six cells survive to index 20

The outer pair uses the q₆=0 receipt. The others lie on
the newly entered diagonal or its exposed neighbor.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem shore (z : Span f r t u o p) (l : u=t+10) :
    (run (viewed f.toState u r p) 20).board (-4,4)=false ∧
    (run (viewed f.toState u r p) 20).board (-6,3)=false ∧
    (run (viewed f.toState u r p) 20).board (-6,4)=false ∧
    (run (viewed f.toState u r p) 20).board (-5,4)=false ∧
    (run (viewed f.toState u r p) 20).board (-6,5)=false ∧
    (run (viewed f.toState u r p) 20).board (-5,5)=false := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨h,w,_⟩ := Rudder.footprint z (by omega)
  have m := w 3 (.inr (by decide))
  have j := w 6 (.inr (by decide))
  rw [Ready,normalized] at h
  rw [normalized] at m j
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  have y := (Tern.shadow (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide))
    (Yard.white e.toArrival (by decide))).2.2
  rw [viewed,y]
  have b := e.off (by decide : (6:Int)≠2)
  have d := (e.hole (by decide : (6:Int)≠2)).mp j
  unfold histogram at j
  refine ⟨Yard.white (p:=(-4,4)) e.toArrival (by decide),?_,?_,
    Lumen.first_lane (p:=(-5,4)) e.toArrival (by decide) (by decide),
    Lumen.first_lane (p:=(-6,5)) e.toArrival (by decide) (by decide),
    Yard.white (p:=(-5,5)) e.toArrival (by decide)⟩
  · exact Skiff.white.mp (show bit (normalize r p f.toState) (Q 6) (n+3)=0 by omega)
  exact Skiff.white.mp ((Skiff.upper e (by decide : (6:Int)≠1)).trans d.1)

#print axioms shore
end LangtonsAnt.Pigment.Gaff

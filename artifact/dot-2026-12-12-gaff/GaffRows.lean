import GaffPanel

/-!
# One further lower row outside the sweep

The q₅=0 receipt initializes (−5,2) white. A possible
later black read here must be explained by an actual hit;
it is not inferred from its neighbor's color.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem rows (z : Span f r t u o p) (l : u=t+10) :
    (run (viewed f.toState u r p) 20).board (-5,2)=false := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨h,w,_⟩ := Rudder.footprint z (by omega)
  have m := w 3 (.inr (by decide))
  have j := w 5 (.inr (by decide))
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
  have b := e.off (by decide : (5:Int)≠2)
  have d := (e.hole (by decide : (5:Int)≠2)).mp j
  unfold histogram at j
  exact Skiff.white.mp (show bit (normalize r p f.toState) (Q 5) (n+3)=0 by omega)

#print axioms rows
end LangtonsAnt.Pigment.Gaff

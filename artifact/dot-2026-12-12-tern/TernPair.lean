import TernLoop

/-!
# Every ten-step diagonal gap forces a successor gap of at least 34

The successor is a first east record two levels higher in the
same chart. Its existence is an explicit premise. No conclusion
about realizing the value 34 is needed.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 780000
variable {s : State} {f : FiniteState} {r : Direction} {o p q : Point}
  {t u v n : Nat}

theorem empty_four (e : Fresh s n) (g : histogram s n 4=0) :
    (run s (n+3)).board (-4,1)=false := by
  have x := e.off (by decide : (4:Int)≠2)
  have y := (e.hole (by decide : (4:Int)≠2)).mp g
  unfold histogram at g
  exact Skiff.white.mp (show bit s (Q 4) (n+3)=0 by omega)

theorem receipt (z : Span f r t u o p) (l : u=t+10) : Frame (viewed f.toState u r p) := by
  obtain ⟨a,b⟩ := handoff z l
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨h,w,_⟩ := Rudder.footprint z (by omega)
  have m := w 3 (.inr (by decide))
  have j := w 4 (.inr (by decide))
  rw [Ready,normalized] at h
  rw [normalized] at m j
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  exact frame (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide)) (Yard.white e.toArrival (by decide))
    (empty_four e j) a b

theorem gap (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q) : u+34≤v :=
  Retreat.bound w (receipt z l).pass (Rudder.delay z (by omega))

theorem pair (z : Span f r t u o p) (l : u<t+22) (w : Span f r u v p q) :
    t+44≤v ∧ u+28≤v := by
  have a := Rudder.next z l w
  refine ⟨?_,a⟩
  rcases Wake.roster z with ⟨_,b,_⟩|⟨_,_,b,_⟩|⟨_,_,b,_⟩|⟨_,b⟩
  · have h := gap z b w;omega
  · omega
  · omega
  omega

#print axioms empty_four
#print axioms receipt
#print axioms gap
#print axioms pair
end LangtonsAnt.Pigment.Tern

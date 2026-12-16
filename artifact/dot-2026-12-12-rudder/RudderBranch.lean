import RudderBend

/-!
# Longer compulsory delays in the q₂=3 fork

The first-arrival inequalities hold without any hypothesis of a
subsequent record. When there is a subsequent record, the delay
also bounds its time increment.
-/
namespace LangtonsAnt.Pigment.Rudder
open Inlet Sluice Tack
open Yard (Delay)
set_option maxHeartbeats 770000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {n t u : Nat}

theorem clean (e : Fresh s n) (h : histogram s n 3=0) :
    (run s (n+3)).board (-3,0)=false := by
  have v := e.off (by decide : (3:Int)≠2)
  have w := (e.hole (by decide : (3:Int)≠2)).mp h
  unfold histogram at h
  exact Skiff.white.mp (show bit s (Q 3) (n+3)=0 by omega)

theorem armed (a : High f t r o) (h : Ready f.toState t r o) :
    Sweep (viewed f.toState t r o) := by
  obtain ⟨m,rfl,e⟩ := fresh a.site a.high
  rw [Ready,normalized] at h
  exact Tack.long e h

theorem fork (a : High f t r o) (h : Ready f.toState t r o) :
    (profile f.toState t r o 3=0 ∧ Delay (viewed f.toState t r o) 28) ∨
    (profile f.toState t r o 3=1) ∨
    (profile f.toState t r o 3=2 ∧ Delay (viewed f.toState t r o) 24) := by
  obtain ⟨m,rfl,e⟩ := fresh a.site a.high
  rw [Ready,normalized] at h
  rw [normalized]
  have x := Tack.long e h
  rcases Yard.receipt e h with ⟨q,v⟩|⟨q,_⟩|⟨q,v,w⟩
  · exact .inl ⟨q,upper x v (clean e q) (Lumen.first_lane e.toArrival (by decide)
      (by decide)) (Yard.white e.toArrival (by decide))⟩
  · exact .inr (.inl q)
  exact .inr (.inr ⟨q,lower x v w⟩)

theorem gaps (z : Span f r t u o p) (h : Ready f.toState t r o) :
    (profile f.toState t r o 3=0 ∧ t+28≤u) ∨
    (profile f.toState t r o 3=1 ∧ u=t+20) ∨
    (profile f.toState t r o 3=2 ∧ t+24≤u) := by
  rcases fork z.first h with ⟨v,d⟩|v|⟨v,d⟩
  · exact .inl ⟨v,Yard.wait_for z d⟩
  · exact .inr (.inl ⟨v,(Yard.exact_twenty z h).2.mpr v⟩)
  exact .inr (.inr ⟨v,Yard.wait_for z d⟩)

#print axioms clean
#print axioms armed
#print axioms fork
#print axioms gaps
end LangtonsAnt.Pigment.Rudder

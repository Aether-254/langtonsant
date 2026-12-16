import PennonWhite
import TernPair

/-!
# The two inherited western bits after twenty updates

Use the exact old-loop counts, not a guess about colors behind
the new record. Both transported bits are white.
-/
namespace LangtonsAnt.Pigment.Pennon
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem handoff (z : Span f r t u o p) (l : u=t+20) :
    (viewed f.toState u r p).board (-3,-1)=false ∧
    (viewed f.toState u r p).board (-3,-2)=false := by
  have h : profile f.toState t r o 2=3 ∧ profile f.toState t r o 3=1 ∧ p=place r o (0,2) := by
    rcases Wake.roster z with ⟨_,b,_⟩|⟨_,_,b,_⟩|⟨a,b,_,d⟩|⟨_,b⟩
    · omega
    · omega
    · exact ⟨a,b,d⟩
    omega
  obtain ⟨a,b,d⟩ := h
  rw [l,d,recenter (a:=(-3,1)) _ _ _ _ _ rfl,recenter (a:=(-3,0)) _ _ _ _ _ rfl]
  obtain ⟨n,rfl,e⟩ := fresh z.first.site z.first.high
  rw [normalized] at a b
  rcases Yard.receipt e a with ⟨x,_⟩|⟨_,x,y⟩|⟨x,_⟩
  · omega
  · exact washed (Tack.long e a) x y
  omega

theorem receipt (z : Span f r t u o p) (l : u=t+20) : Tern.Frame (viewed f.toState u r p) := by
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
  exact Tern.frame (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide)) (Yard.white e.toArrival (by decide))
    (Tern.empty_four e j) a b

#print axioms handoff
#print axioms receipt
end LangtonsAnt.Pigment.Pennon

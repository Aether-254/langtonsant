import SpritDark
import SpritFrame
import PennonWhite
import TernPair

/-!
# Transfer the lower pair into the next record chart

The displacement is exactly (1,1), so neither exceptional
bit is part of the generic three-count receipt.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem handoff (z : Span f r t u o p) (l : u=t+18) :
    (viewed f.toState u r p).board (-3,-1)=true ∧
    (viewed f.toState u r p).board (-4,-1)=true := by
  have h : profile f.toState t r o 2=2 ∧ Wake.Switch (viewed f.toState t r o) ∧
      p=place r o (1,1) := by
    rcases Wake.roster z with ⟨_,b,_⟩|⟨a,b,_,d⟩|⟨_,_,b,_⟩|⟨_,b⟩
    · omega
    · exact ⟨a,b,d⟩
    · omega
    omega
  obtain ⟨a,b,d⟩ := h
  rw [l,d,Pennon.recenter (a:=(-2,0)) _ _ _ _ _ rfl,
    Pennon.recenter (a:=(-3,0)) _ _ _ _ _ rfl]
  exact dark (Wake.light z.first a).1 b

theorem receipt (z : Span f r t u o p) (l : u=t+18) : Frame (viewed f.toState u r p) := by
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
    (Tern.empty_four e j) a b

#print axioms handoff
#print axioms receipt
end LangtonsAnt.Pigment.Sprit

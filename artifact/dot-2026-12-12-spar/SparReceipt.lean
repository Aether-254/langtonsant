import SparMiddle
import MastWindow

/-!
# Extending the receipt to the neighboring perches

After any gap below 24 the new sweep touches (−2,2) at
time sixteen and has four prescribed whites and two blacks at
time twenty. No color below (−3,0) is imposed here.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

structure Chart (s : State) : Prop where
  early : (run s 16).pos=(-2,2)
  start : Pin s 20 (-4,0) .west
  trace : Tern.Trace s 20
  center : (run s 20).board (-2,1)=true
  a : (run s 20).board (-1,0)=false
  b : (run s 20).board (-1,-1)=false
  c : (run s 20).board (-3,2)=true
  d : (run s 20).board (-4,2)=false
  e : (run s 20).board (-4,3)=false

theorem chart (a : Sweep s) (x : s.board (-3,1)=false) (l : s.board (-3,0)=false)
    (q : s.board (-3,2)=false) (w : s.board (-2,2)=false)
    (d : s.board (-4,2)=false) (e : s.board (-4,3)=false) : Chart s := by
  obtain ⟨h,b⟩ := Yard.corner a
  have y : (run s 14).board (-3,1)=false := by rw [b];exact x
  have u : (run s 14).board (-3,2)=false := by rw [b];exact q
  have p : Pin s 15 (-3,2) .north := h.next y
  have r : Pin s 16 (-2,2) .east := p.next (h.keep u (by decide))
  obtain ⟨z,t,c⟩ := Tern.shadow a x l q w
  refine ⟨r.atP,z,t,?_,?_,?_,?_,?_,?_⟩ <;> rw [c]
  · change (!Yard.shadow s.board (-2,1))=true
    rw [←b,(Yard.corners a).2.1];rfl
  · change (!(!(!s.board (-1,0))))=false
    rw [a.c3];rfl
  · change (!(!s.board (-1,-1)))=false
    rw [a.c2];rfl
  · change (!s.board (-3,2))=true
    rw [q];rfl
  · exact d
  exact e

theorem receipt (z : Span f r t u o p) (l : u<t+24) : Chart (viewed f.toState u r p) := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨h,w,_⟩ := Mast.frontier z l
  have m := w 3 (by decide)
  have j := w 4 (by decide)
  rw [Ready,normalized] at h
  rw [normalized] at m j
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  have y := (e.hole (by decide : (4:Int)≠2)).mp j
  exact chart (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide)) (Yard.white e.toArrival (by decide))
    (Skiff.white.mp ((Skiff.upper e (by decide : (4:Int)≠1)).trans y.1))
    (Lumen.first_lane e.toArrival (by decide) (by decide))

#print axioms chart
#print axioms receipt
end LangtonsAnt.Pigment.Spar

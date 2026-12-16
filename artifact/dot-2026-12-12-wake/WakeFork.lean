import WakeTrap

/-!
# Three retreat patterns outside the two-black switch

The deep case has already returned once to height H, at (−2,2).
The earlier credit is therefore no farther left than −2. The
other cases stay strictly under H after local step zero through 13.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Tack
set_option maxHeartbeats 840000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point} {t u : Nat}

inductive Remote (s : State) : Prop where
  | west {q : Point} : Pin s 10 q .west → q.1= -5 → Below s 14 → Remote s
  | side : Pin s 12 (-4,0) .west → Below s 14 → Remote s
  | deep : Pin s 16 (-4,2) .west → Yard.Delay s 18 → Floor s (-2) → Remote s

theorem Remote.bound (z : Span f r t u o p) (b : Remote (viewed f.toState t r o)) :
    t+22≤u := by
  cases b with
  | west a c d => exact slow z d a c
  | side a d => exact trap z a (d.delay z.first.first) (d.floor z.first.first) (by decide)
  | deep a d g => exact trap z a d g (by decide)

structure Pale (s : State) : Prop where
  x : s.board (-3,2)=false
  y : s.board (-2,2)=false
  z : s.board (-2,1)=false

theorem pale (v : Arrival s (t+3)) : Pale (run s (t+3)) :=
  ⟨Lumen.first_lane v (by decide) (by decide),Yard.white v (by decide),
   Lumen.first_lane v (by decide) (by decide)⟩

theorem high_side (a : Lamps s) (c : Pale s) (p9 : Pin s 9 (-4,1) .north)
    (p10 : Pin s 10 (-3,1) .east) (k : (run s 10).board (-3,1)=true) :
    Remote s := by
  obtain ⟨p8,b,d⟩ := a.retreat
  have x : (run s 8).board (-3,2)=false := by rw [b];exact c.x
  have y : (run s 8).board (-2,2)=false := by rw [b];exact c.y
  have z : (run s 8).board (-2,1)=false := by rw [b];exact c.z
  have p11 : Pin s 11 (-3,2) .north := p10.next k
  have c11 : (run s 11).board (-3,2)=false :=
    p10.keep (p9.keep (p8.keep x (by decide)) (by decide)) (by decide)
  have p12 : Pin s 12 (-2,2) .east := p11.next c11
  have p13 : Pin s 13 (-2,1) .south :=
    p12.next (p11.keep (p10.keep (p9.keep (p8.keep y (by decide)) (by decide))
      (by decide)) (by decide))
  have p14 : Pin s 14 (-3,1) .west :=
    p13.next (p12.keep (p11.keep (p10.keep (p9.keep (p8.keep z (by decide)) (by decide))
      (by decide)) (by decide)) (by decide))
  have p15 : Pin s 15 (-3,2) .north :=
    p14.next (p13.keep (p12.keep (p11.keep (p10.toggle k) (by decide)) (by decide)) (by decide))
  have p16 : Pin s 16 (-4,2) .west :=
    p15.next (p14.keep (p13.keep (p12.keep (p11.toggle c11) (by decide))
      (by decide)) (by decide))
  have d12 : Below s 12 := d.walk p10.atP (by decide)
  have d14 : Yard.Delay s 14 := (d.delay a.toFour).walk p10.atP (by decide)
  refine .deep p16 (d14.walk p14.atP (by decide)) ?_
  intro i l g
  rcases (show i=0 ∨ (0<i ∧ i<12) ∨ i=12 ∨ i=13 by omega) with rfl|h|rfl|rfl
  · rw [a.zero.atP];decide
  · have j := d12 i h.1 h.2;omega
  · rw [p12.atP];decide
  rw [p13.atP];decide

#print axioms Remote.bound
#print axioms pale
#print axioms high_side
end LangtonsAnt.Pigment.Wake

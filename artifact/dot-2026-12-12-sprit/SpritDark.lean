import WakeRoster

/-!
# Two black outputs at the end of an eighteen-step span

Two cells touched during the outbound eight-step retreat
are both white at index eight. Each is read once on the
return, and both are still black when the record is reached.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Wake (Lamps Switch)

theorem dark (a : Lamps s) (h : Switch s) :
    (run s 18).board (-2,0)=true ∧ (run s 18).board (-3,0)=true := by
  obtain ⟨p8,b,_⟩ := a.retreat
  have c8 : (run s 8).board (-4,0)=true := by rw [b];exact h.1
  have c9 : (run s 8).board (-4,-1)=true := by rw [b];exact h.2
  obtain ⟨c10,c11,c12,c13,c14,c15,c16⟩ := a.corners
  have p9 : Pin s 9 (-4,-1) .south := p8.next c8
  have p10 : Pin s 10 (-3,-1) .east := p9.next (p8.keep c9 (by decide))
  have p11 : Pin s 11 (-3,0) .north := p10.next (p9.keep (p8.keep c10 (by decide)) (by decide))
  have p12 : Pin s 12 (-2,0) .east :=
    p11.next (p10.keep (p9.keep (p8.keep c11 (by decide)) (by decide)) (by decide))
  have p13 : Pin s 13 (-2,-1) .south :=
    p12.next (p11.keep (p10.keep (p9.keep (p8.keep c12 (by decide)) (by decide))
      (by decide)) (by decide))
  have p14 : Pin s 14 (-1,-1) .east :=
    p13.next (p12.keep (p11.keep (p10.keep (p9.keep (p8.keep c13 (by decide))
      (by decide)) (by decide)) (by decide)) (by decide))
  have p15 : Pin s 15 (-1,0) .north :=
    p14.next (p13.keep (p12.keep (p11.keep (p10.keep (p9.keep (p8.keep c14 (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
  have p16 : Pin s 16 (0,0) .east :=
    p15.next (p14.keep (p13.keep (p12.keep (p11.keep (p10.keep (p9.keep (p8.keep c15
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
  have p17 : Pin s 17 (0,1) .north :=
    p16.next (p15.keep (p14.keep (p13.keep (p12.keep (p11.keep (p10.keep (p9.keep
      (p8.keep c16 (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide))
  have a₁ := p11.toggle (p10.keep (p9.keep (p8.keep c11 (by decide)) (by decide)) (by decide))
  have a₂ := p12.toggle (p11.keep (p10.keep (p9.keep (p8.keep c12
    (by decide)) (by decide)) (by decide)) (by decide))
  have j := p14.keep (p13.keep (p12.keep a₁ (by decide)) (by decide)) (by decide)
  have k := p14.keep (p13.keep a₂ (by decide)) (by decide)
  exact ⟨p17.keep (p16.keep (p15.keep k (by decide)) (by decide)) (by decide),
    p17.keep (p16.keep (p15.keep j (by decide)) (by decide)) (by decide)⟩

#print axioms dark
end LangtonsAnt.Pigment.Sprit

import WakeEight

/-!
# Positive receiver for the unedited eighteen-step passage

The switch consists of two specified black positions at local
time zero, both still untouched by the eight-step retreat. The
north neighbor of the initial head is fresh.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Tack
set_option maxHeartbeats 840000
variable {s : State}

def Switch (s : State) := s.board (-4,0)=true ∧ s.board (-4,-1)=true

theorem fast (a : Lamps s) (h : Switch s) (v : s.board (0,1)=false) :
    Yard.Delay s 18 ∧ (run s 17).pos=(0,1) ∧ (run s 18).pos=(1,1) := by
  obtain ⟨p8,b,d⟩ := a.retreat
  have c8 : (run s 8).board (-4,0)=true := by rw [b];exact h.1
  have c9 : (run s 8).board (-4,-1)=true := by rw [b];exact h.2
  have c17 : (run s 8).board (0,1)=false := by rw [b];exact v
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
  have p18 : Pin s 18 (1,1) .east :=
    p17.next (p16.keep (p15.keep (p14.keep (p13.keep (p12.keep (p11.keep (p10.keep
      (p9.keep (p8.keep c17 (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
  have l : Yard.Delay s 16 := (d.delay a.toFour).walk p10.atP (by decide)
  exact ⟨l.walk p16.atP (by decide),p17.atP,p18.atP⟩

#print axioms fast
end LangtonsAnt.Pigment.Wake

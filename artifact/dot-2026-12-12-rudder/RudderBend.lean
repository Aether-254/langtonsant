import WakeRoster

/-!
# A mandatory descent after the westward bend

A white (−3,1) prevents an uninterrupted climb from (−4,0)
when the incoming heading is west. The two possible arrival times
in the q₂=3 fork will be 16 and 20.
-/
namespace LangtonsAnt.Pigment.Rudder
open Inlet Tack
open Yard (Delay)
set_option maxHeartbeats 810000
variable {s : State} {j : Nat}

theorem bend (a : Pin s j (-4,0) .west) (d : Delay s j)
    (w : (run s j).board (-3,1)=false) : Delay s (j+8) := by
  have h : Delay s (j+1) := d.walk a.atP (by rw [show weight (-4,0)= -4 by rfl];omega)
  cases x : (run s j).board (-4,0) with
  | true =>
    have b : Pin s (j+1) (-4,-1) .south := a.next x
    exact h.walk b.atP (by rw [show weight (-4,-1)= -5 by rfl];omega)
  | false =>
    have b : Pin s (j+1) (-4,1) .north := a.next x
    have k : Delay s (j+2) := h.walk b.atP (by rw [show weight (-4,1)= -3 by rfl];omega)
    cases y : (run s (j+1)).board (-4,1) with
    | true =>
      have c : Pin s (j+2) (-5,1) .west := b.next y
      exact k.walk c.atP (by rw [show weight (-5,1)= -4 by rfl];omega)
    | false =>
      have c : Pin s (j+2) (-3,1) .east := b.next y
      have l : Delay s (j+3) := k.walk c.atP (by rw [show weight (-3,1)= -2 by rfl];omega)
      have f : Pin s (j+3) (-3,0) .south := c.next (b.keep (a.keep w (by decide)) (by decide))
      exact l.walk f.atP (by rw [show weight (-3,0)= -3 by rfl];omega)

theorem lower (a : Sweep s) (x : s.board (-3,1)=true) (q : s.board (-3,0)=false) :
    Delay s 24 := by
  obtain ⟨h,b⟩ := Yard.corner a
  have y : (run s 14).board (-3,1)=true := by rw [b];exact x
  have u : (run s 14).board (-3,0)=false := by rw [b];exact q
  have p : Pin s 15 (-3,0) .south := h.next y
  have r : Pin s 16 (-4,0) .west := p.next (h.keep u (by decide))
  have d : Delay s 16 := fun i j => Yard.long a i (by omega)
  exact bend r d (p.keep (h.toggle y) (by decide))

theorem upper (a : Sweep s) (x : s.board (-3,1)=false) (l : s.board (-3,0)=false)
    (q : s.board (-3,2)=false) (w : s.board (-2,2)=false) : Delay s 28 := by
  obtain ⟨h,b⟩ := Yard.corner a
  have y : (run s 14).board (-3,1)=false := by rw [b];exact x
  have u : (run s 14).board (-3,2)=false := by rw [b];exact q
  have v : (run s 14).board (-2,2)=false := by rw [b];exact w
  have m : (run s 14).board (-3,0)=false := by rw [b];exact l
  have p : Pin s 15 (-3,2) .north := h.next y
  have r : Pin s 16 (-2,2) .east := p.next (h.keep u (by decide))
  have e : Pin s 17 (-2,1) .south := r.next (p.keep (h.keep v (by decide)) (by decide))
  have z : Pin s 18 (-3,1) .west :=
    e.next (r.keep (p.keep (h.keep (Yard.corners a).2.1 (by decide)) (by decide)) (by decide))
  have i : (run s 18).board (-3,1)=true :=
    e.keep (r.keep (p.keep (h.toggle y) (by decide)) (by decide)) (by decide)
  have k : Pin s 19 (-3,0) .south := z.next i
  have f : Pin s 20 (-4,0) .west :=
    k.next (z.keep (e.keep (r.keep (p.keep (h.keep m (by decide)) (by decide)) (by decide))
      (by decide)) (by decide))
  have d : Delay s 20 := (Yard.long a).walk z.atP (by decide)
  exact bend f d (k.keep (z.toggle i) (by decide))

#print axioms bend
#print axioms lower
#print axioms upper
end LangtonsAnt.Pigment.Rudder

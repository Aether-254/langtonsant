import YardCorner

/-!
# The three possible continuations at the left corner

These inputs specify pre-read colors at the original local origin
time, not colors at update 14. The shadow theorem supplies the
verified transport of those bits.
-/
namespace LangtonsAnt.Pigment.Yard
open Inlet Tack
set_option maxHeartbeats 790000
variable {s : State}

theorem high_exit (a : Sweep s) (x : s.board (-3,1)=true) (q : s.board (-3,0)=true)
    (w : s.board (-1,2)=false) :
    Delay s 20 ∧ (run s 19).pos=(-1,2) ∧ (run s 20).pos=(0,2) := by
  obtain ⟨h,b⟩ := corner a
  obtain ⟨c,d,e⟩ := corners a
  have y : (run s 14).board (-3,1)=true := by rw [b];exact x
  have u : (run s 14).board (-3,0)=true := by rw [b];exact q
  have z : (run s 14).board (-1,2)=false := by rw [b];exact w
  have p : Pin s 15 (-3,0) .south := h.next y
  have r : Pin s 16 (-2,0) .east := p.next (h.keep u (by decide))
  have v : Pin s 17 (-2,1) .north := r.next (p.keep (h.keep c (by decide)) (by decide))
  have f : Pin s 18 (-1,1) .east :=
    v.next (r.keep (p.keep (h.keep d (by decide)) (by decide)) (by decide))
  have g : Pin s 19 (-1,2) .north :=
    f.next (v.keep (r.keep (p.keep (h.keep e (by decide)) (by decide)) (by decide)) (by decide))
  have k : Pin s 20 (0,2) .east :=
    g.next (f.keep (v.keep (r.keep (p.keep (h.keep z (by decide)) (by decide))
      (by decide)) (by decide)) (by decide))
  have m : Delay s 18 := Yard.long a
  exact ⟨m.walk f.atP (by decide),g.atP,k.atP⟩

theorem low_exit (a : Sweep s) (x : s.board (-3,1)=true) (q : s.board (-3,0)=false) :
    Delay s 22 := by
  obtain ⟨h,b⟩ := corner a
  have y : (run s 14).board (-3,1)=true := by rw [b];exact x
  have u : (run s 14).board (-3,0)=false := by rw [b];exact q
  have p : Pin s 15 (-3,0) .south := h.next y
  have r : Pin s 16 (-4,0) .west := p.next (h.keep u (by decide))
  have d : Delay s 16 := fun i j => Yard.long a i (by omega)
  exact d.walk r.atP (by decide)

theorem side_exit (a : Sweep s) (x : s.board (-3,1)=false)
    (q : s.board (-3,2)=false) (w : s.board (-2,2)=false) : Delay s 22 := by
  obtain ⟨h,b⟩ := corner a
  have y : (run s 14).board (-3,1)=false := by rw [b];exact x
  have u : (run s 14).board (-3,2)=false := by rw [b];exact q
  have v : (run s 14).board (-2,2)=false := by rw [b];exact w
  have p : Pin s 15 (-3,2) .north := h.next y
  have r : Pin s 16 (-2,2) .east := p.next (h.keep u (by decide))
  have e : Pin s 17 (-2,1) .south := r.next (p.keep (h.keep v (by decide)) (by decide))
  have z : Pin s 18 (-3,1) .west :=
    e.next (r.keep (p.keep (h.keep (corners a).2.1 (by decide)) (by decide)) (by decide))
  exact (Yard.long a).walk z.atP (by decide)

#print axioms high_exit
#print axioms low_exit
#print axioms side_exit
end LangtonsAnt.Pigment.Yard

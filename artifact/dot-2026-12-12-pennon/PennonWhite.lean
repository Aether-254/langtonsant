import TernLoop

/-!
# Two black cells consumed during a 20-update jump

The lower bend through indices 14 and 15 is followed by
four positions strictly farther east. The two white outputs
will be recentered at the second record.
-/
namespace LangtonsAnt.Pigment.Pennon
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem washed (a : Sweep s) (x : s.board (-3,1)=true) (q : s.board (-3,0)=true) :
    (run s 20).board (-3,1)=false ∧ (run s 20).board (-3,0)=false := by
  obtain ⟨h,b⟩ := Yard.corner a
  obtain ⟨c,d,e⟩ := Yard.corners a
  have y : (run s 14).board (-3,1)=true := by rw [b];exact x
  have u : (run s 14).board (-3,0)=true := by rw [b];exact q
  have p : Pin s 15 (-3,0) .south := h.next y
  have r : Pin s 16 (-2,0) .east := p.next (h.keep u (by decide))
  have v : Pin s 17 (-2,1) .north := r.next (p.keep (h.keep c (by decide)) (by decide))
  have f : Pin s 18 (-1,1) .east :=
    v.next (r.keep (p.keep (h.keep d (by decide)) (by decide)) (by decide))
  have g : Pin s 19 (-1,2) .north :=
    f.next (v.keep (r.keep (p.keep (h.keep e (by decide)) (by decide)) (by decide)) (by decide))
  have j := r.keep (p.keep (h.toggle y) (by decide)) (by decide)
  have k := r.keep (p.toggle (h.keep u (by decide))) (by decide)
  exact ⟨g.keep (f.keep (v.keep j (by decide)) (by decide)) (by decide),
    g.keep (f.keep (v.keep k (by decide)) (by decide)) (by decide)⟩

theorem recenter {a b c : Point} (s : State) (t k : Nat) (r : Direction) (o : Point)
    (h : a=addPoint c b) :
    (viewed s (t+k) r (place r o c)).board b=(run (viewed s t r o) k).board a := by
  rw [viewed,viewed,←run_add,normalize_run,normalize_run]
  rw [←Bight.view,Bight.view_bit,←Bight.view,Bight.view_bit,chain r o h]

#print axioms washed
#print axioms recenter
end LangtonsAnt.Pigment.Pennon

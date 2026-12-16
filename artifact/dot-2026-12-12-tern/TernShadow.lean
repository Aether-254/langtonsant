import TernTrap

/-!
# The transfer from q₂=3, q₃=0 up to the western corner

Every contact at elevation zero before step 20 is priced.
The exact board circuit is recorded so the branches use colors
at step 20, not stale pre-launch colors.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
set_option maxHeartbeats 820000
variable {s : State}

def ink (b : Board) : Board :=
  flip (flip (flip (flip (flip (flip (Yard.shadow b) (-3,1)) (-3,2)) (-2,2))
    (-2,1)) (-3,1)) (-3,0)

theorem mark (a : Sweep s) : Trace s 15 := by
  have e := Yard.rails a
  have w : Trace s 6 := by
    intro i l h
    by_cases x : i=0
    · rw [x,a.zero.atP];decide
    have u := Rudder.six a.toFour i (by omega) l
    omega
  have d7 := w.touch a.rhythm.at6 (by decide)
  have d8 : Trace s 8 := d7.walk e.p7.atP (by decide)
  have d10 : Trace s 10 := d8.walk a.rhythm.at8 (by decide)
  have d12 : Trace s 12 := d10.walk e.p10.atP (by decide)
  have d14 : Trace s 14 := d12.walk a.rhythm.at12 (by decide)
  exact d14.walk a.rhythm.at14 (by decide)

theorem shadow (a : Sweep s) (x : s.board (-3,1)=false) (l : s.board (-3,0)=false)
    (q : s.board (-3,2)=false) (w : s.board (-2,2)=false) :
    Pin s 20 (-4,0) .west ∧ Trace s 20 ∧ (run s 20).board=ink s.board := by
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
  have d16 : Trace s 16 := (mark a).walk p.atP (by decide)
  have d17 := d16.touch r.atP (by decide)
  have d18 : Trace s 18 := d17.walk e.atP (by decide)
  refine ⟨f,d18.walk z.atP (by decide),?_⟩
  rw [Yard.paint k.atP,Yard.paint z.atP,Yard.paint e.atP,Yard.paint r.atP,
    Yard.paint p.atP,Yard.paint h.atP,b]
  rfl

#print axioms mark
#print axioms shadow
end LangtonsAnt.Pigment.Tern

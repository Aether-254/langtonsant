import WakeBelow

/-!
# The forced eight-step retreat in the q₂=2 branch

The last six visits before the record determine all eight steps.
At index 8 the ant is at (−4,0), facing west, and the entire
board update is known as a function of the original board.
-/
namespace LangtonsAnt.Pigment.Wake
open Tack
set_option maxHeartbeats 810000
variable {s : State}

def dyed (b : Board) : Board :=
  flip (flip (flip (flip (flip (flip (flip (flip b (0,0)) (0,-1)) (-1,-1)) (-1,0))
    (-2,0)) (-2,-1)) (-3,-1)) (-3,0)

theorem Lamps.retreat (a : Lamps s) :
    Pin s 8 (-4,0) .west ∧ (run s 8).board=dyed s.board ∧ Below s 10 := by
  have p0 := a.zero
  obtain ⟨p1,p2,p3,p4⟩ := a.turns
  have c4 : (run s 4).board (-2,0)=true :=
    p3.keep (p2.keep (p1.keep (p0.keep a.c4 (by decide)) (by decide)) (by decide)) (by decide)
  have p5 : Pin s 5 (-2,-1) .south := p4.next c4
  have c5 : (run s 5).board (-2,-1)=false :=
    p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c5 (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)
  have p6 : Pin s 6 (-3,-1) .west := p5.next c5
  have c6 : (run s 6).board (-3,-1)=false :=
    p5.keep (p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c6 (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)
  have p7 : Pin s 7 (-3,0) .north := p6.next c6
  have c7 : (run s 7).board (-3,0)=true :=
    p6.keep (p5.keep (p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c7 (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  refine ⟨p7.next c7,?_,?_⟩
  · rw [Yard.paint p7.atP,Yard.paint p6.atP,Yard.paint p5.atP,Yard.paint p4.atP,
      Yard.paint p3.atP,Yard.paint p2.atP,Yard.paint p1.atP,Yard.paint p0.atP]
    rfl
  have d2 : Below s 2 := (start s).walk p1.atP (by decide)
  have d4 : Below s 4 := d2.walk p2.atP (by decide)
  have d6 : Below s 6 := d4.walk p4.atP (by decide)
  exact d6.walk p6.atP (by decide)

theorem Lamps.corners (a : Lamps s) :
    (run s 8).board (-3,-1)=true ∧ (run s 8).board (-3,0)=false ∧
    (run s 8).board (-2,0)=false ∧ (run s 8).board (-2,-1)=true ∧
    (run s 8).board (-1,-1)=true ∧ (run s 8).board (-1,0)=false ∧
    (run s 8).board (0,0)=true := by
  rw [a.retreat.2.1]
  change (!s.board (-3,-1))=true ∧ (!s.board (-3,0))=false ∧
    (!s.board (-2,0))=false ∧ (!s.board (-2,-1))=true ∧
    (!s.board (-1,-1))=true ∧ (!s.board (-1,0))=false ∧ (!s.board (0,0))=true
  rw [a.c6,a.c7,a.c4,a.c5,a.c2,a.c3,a.c0]
  decide

#print axioms Lamps.retreat
#print axioms Lamps.corners
end LangtonsAnt.Pigment.Wake

import YardTrace

/-!
# Exact state handoff at local index 14

The board expression below is derived from the proved path rather
than an assumption about the lower, unobserved part of the board.
-/
namespace LangtonsAnt.Pigment.Yard
open Inlet Tack
set_option maxHeartbeats 805000
variable {s : State} {p : Point} {j : Nat}

theorem paint (h : (run s j).pos=p) :
    (run s (j+1)).board=flip (run s j).board p := by rw [←h];rfl

def shadow (b : Board) : Board :=
  flip (flip (flip (flip (flip (flip (flip (flip (flip (flip (flip (flip (flip (flip b (0,0)) (0,-1)) (-1,-1)) (-1,0)) (-2,0))
    (-2,1)) (-1,1)) (-1,0)) (-2,0)) (-2,-1))
    (-1,-1)) (-1,0)) (-2,0)) (-2,1)

theorem corner (a : Sweep s) :
    Pin s 14 (-3,1) .west ∧ (run s 14).board=shadow s.board := by
  have e := rails a
  have w := a.rhythm
  obtain ⟨p1,p2,p3,p4⟩ := a.turns
  refine ⟨incoming w.at13 w.at14 rfl,?_⟩
  rw [paint w.at13,paint w.at12,paint e.p11.atP,paint e.p10.atP,paint e.p9.atP,
    paint w.at8,paint e.p7.atP,paint w.at6,paint w.at5,paint p4.atP,
    paint p3.atP,paint p2.atP,paint p1.atP,paint a.zero.atP]
  rfl

theorem corners (a : Sweep s) :
    (run s 14).board (-2,0)=true ∧ (run s 14).board (-2,1)=false ∧
    (run s 14).board (-1,1)=true := by
  rw [(corner a).2]
  change (!(!(!s.board (-2,0))))=true ∧ (!(!s.board (-2,1)))=false ∧ (!s.board (-1,1))=true
  rw [a.c4,a.c5,a.c6]
  exact ⟨rfl,rfl,rfl⟩

#print axioms paint
#print axioms corner
#print axioms corners
end LangtonsAnt.Pigment.Yard

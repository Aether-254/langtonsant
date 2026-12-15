import RibbonInner

/-!
# An effective 39-step axial allowance

Between the second mark and the next mark on one axis lies a whole
perpendicular pair, followed by the forced four turns RRRL.
The latter four turns have no net transverse displacement. The
perpendicular pair itself only moves one unit transversely.
This pays for the orientation check at initial width 37.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

variable {s : State} {j : Nat} {z : Bool} {d : Direction}

theorem transverse_coast (h : reads s 4=suffix) (hp : d.horizontal≠s.dir.horizontal) :
    along d (run s 4).pos=along d s.pos := by
  change reads s (3+1)=[false,false,false,true] at h
  rw [reads_cons,reads_cons,reads_cons,reads_cons] at h
  simp only [List.cons.injEq] at h
  let route := fun (p : Point) (e : Direction) (a b c k : Bool) =>
    let e1 := turn a e
    let e2 := turn b e1
    let e3 := turn c e2
    let e4 := turn k e3
    move (move (move (move p e1) e2) e3) e4
  change along d (route s.pos s.dir (s.board s.pos) ((step s).board (step s).pos)
    ((step (step s)).board (step (step s)).pos)
    ((step (step (step s))).board (step (step (step s))).pos))=_
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  cases d <;> cases he : s.dir <;>
    simp [he,Direction.horizontal,route,turn,move,Direction.right,Direction.left,along] at * <;> omega

def Forward (s : State) (j n : Nat) : Prop :=
  along (run s j).dir (run s j).pos-39≤along (run s j).dir (run s (j+n)).pos

theorem Forward.rotate {n : Nat} (h : Forward s j n) (r : Direction) :
    Forward (rotateState r s) j n := by
  rw [Forward,rotate_run,rotate_run]
  simp only [rotateState,along_rotate]
  exact h

theorem Opening.forward (h : Opening s j z) (u : Opening s (j+duration z) (!z)) :
    Forward s (j+gap z) (104-gap z) := by
  have he : (run s j).dir.horizontal≠(run s (j+duration z)).dir.horizontal :=
    Ne.symm (perpendicular s j z)
  have hi : gap z≤duration z ∧ duration z+gap (!z)+4≤104 := by cases z <;> decide
  have ht := travel (run s j).dir (run s (j+gap z)) (duration z-gap z)
  rw [←run_add,show j+gap z+(duration z-gap z)=j+duration z by omega,
    stride,h.first.facing,ite_eq_left rfl] at ht
  have hx := transverse_unit he u.transverse
  have hc := transverse_coast u.coast (d:=(run s j).dir) (by rw [u.first.facing];exact he)
  rw [←run_add] at hc
  let r := duration z+gap (!z)+4
  have hz := travel (run s j).dir (run s (j+duration z+gap (!z)+4)) (104-r)
  rw [←run_add,show j+duration z+gap (!z)+4+(104-r)=j+104 by unfold r;omega] at hz
  have hu : stride (run s j).dir (run s (j+duration z+gap (!z)+4)).dir (104-r) +
      (duration z-gap z)/2≤38 := by
    unfold stride r
    split <;> cases z <;> decide
  rw [Forward,h.first.facing,show j+gap z+(104-gap z)=j+104 by omega]
  unfold Reach at ht hz
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.transverse_coast
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Forward.rotate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Opening.forward

import MastDeep

/-!
# The level-zero contact at twelve in the deep case is isolated

The lower site (−2,1) was clear at launch, untouched by the
eight-step retreat and unreachable until after step eleven.
The hit at twelve therefore forces the two-step descent.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 460000
variable {s : State} {p q : Point} {d : Direction}

theorem fresh12 (a : Wake.Lamps s) : Wake.Below s 12 := by
  have d : Wake.Below s 8 := fun j m n => a.retreat.2.2 j m (by omega)
  exact d.walk a.retreat.1.atP (by decide)

theorem first12 (a : Wake.Lamps s) (b : s.board (-2,2)=false) :
    (run s 12).board (-2,2)=false := by
  rw [board_unchanged_of_avoids]
  · exact b
  intro i l y
  by_cases q : i=0
  · rw [q,a.zero.atP] at y;exact absurd y (by decide)
  have k := fresh12 a i (by omega) l
  rw [y] at k;exact (by decide : ¬weight (-2,2)<0) k

theorem below12 (a : Wake.Lamps s) (b : s.board (-2,1)=false) :
    (run s 12).board (-2,1)=false := by
  rw [show 12=8+4 by rfl,run_add,board_unchanged_of_avoids]
  · rw [a.retreat.2.1];exact b
  intro i l y
  have x := Wake.travel (run s 8) i
  have w : tax (run (run s 8) i).dir≤1 := by unfold tax;split <;> omega
  rw [y,a.retreat.1.atP,a.retreat.1.face,show tax .west=1 by rfl] at x
  simp only at x;omega

theorem ridge (a : Wake.Lamps s) (h : Pin s 16 (-4,2) .west)
    (r : Pin s 12 (-2,2) .east) (b : Wake.Pale s) :
    Pin s 13 (-2,1) .south ∧ Pin s 14 (-3,1) .west ∧ Pin s 15 (-3,2) .north ∧
    (run s 16).board (-3,2)=false := by
  have j : Pin s 13 (-2,1) .south := r.next (first12 a b.y)
  have k : Pin s 14 (-3,1) .west := j.next (r.keep (below12 a b.z) (by decide))
  have q : (run s 15).pos=(-3,2) := by
    have v := move_into s 15
    rw [show 15+1=16 by rfl,h.face,h.atP] at v
    simp only [move,Prod.mk.injEq] at v
    apply Prod.ext <;> simp only <;> omega
  have v : Pin s 15 (-3,2) .north := Yard.incoming k.atP q rfl
  have c : readColor s 15=true := by
    have e : ∀ b, turn b .north=.west → b=true := by intro b;cases b <;> decide
    have w := turn_into s 15
    rw [v.face,show 15+1=16 by rfl,h.face] at w
    exact e _ w
  refine ⟨j,k,v,?_⟩
  rw [show 16=15+1 by rfl,self_read q,c];rfl

#print axioms fresh12
#print axioms first12
#print axioms below12
#print axioms ridge
end LangtonsAnt.Pigment.Mast

import CairnUp
import InletBridge

namespace LangtonsAnt.Pigment.Cairn
open Palette Inlet
open Buoy (place)
set_option maxHeartbeats 820000
variable {s : State} {r : Direction} {H : Int} {t : Nat} {o : Point}

theorem upward (z : weight s.pos<H)
    (a : (H+1)%2=axisParity s) (b : ∃ t, H≤weight (run s t).pos) :
    ∃ j, weight (run s (j+1)).pos=H ∧ (run s (j+1)).dir=.east ∧
      ∀ k<j+1, weight (run s k).pos<H := by
  obtain ⟨t,h,p⟩ := exists_first_nat _ b
  cases t with
  | zero => rw [run_zero] at h;omega
  | succ j =>
    have w := p j (by omega)
    have y := (axisParity_run s (j+1)).trans a.symm
    have eq : weight (run s (j+1)).pos=H := by
      have v : weight (run s (j+1)).pos≤weight (run s j).pos+1 := by
        rw [←move_into s j]
        cases (run s (j+1)).dir <;> simp only [weight,move] <;> omega
      omega
    refine ⟨j,eq,?_,fun k l => Int.lt_of_not_ge (p k l)⟩
    unfold axisParity at y
    rw [eq] at y
    rw [←move_into s j] at eq
    cases d : (run s (j+1)).dir <;> rw [d] at eq y <;>
      simp only [Direction.horizontal,move,weight,↓reduceIte,Bool.false_eq_true] at w eq y <;> omega

theorem arrival (y : (run (chart s r) (t+1)).dir=.east) :
    (run s t).pos=place r (run s (t+1)).pos (-1,0) := by
  rw [chart,rotate_run] at y
  change rotateDir (inverseRotation r) (run s (t+1)).dir=.east at y
  have e : (run s (t+1)).dir=rotateDir r .east := by
    rw [←y,inverse_rotateDir]
  rw [←move_into s t,e]
  cases r <;> apply Prod.ext <;> simp only [place,move,addPoint,rotatePoint,rotateDir,
    Direction.right,Direction.left] <;> omega

theorem Unbounded.record (h : Unbounded s r) (n : Nat) (a : norm s.pos<n) :
    ∃ t o, Bight.level r o=height s r n ∧ Record s t r o := by
  have v := Bight.bounded r s.pos
  have w := phase s r
  have start : weight (chart s r).pos<height s r n := by
    change Bight.level r s.pos<_
    unfold height;omega
  obtain ⟨i,q⟩ := h (height s r n)
  obtain ⟨j,b,c,d⟩ := upward start (horizontal s r n) ⟨i,by rw [chart_pos];exact q⟩
  rw [chart_pos] at b
  refine ⟨j+1,(run s (j+1)).pos,b,rfl,⟨j,rfl,arrival c⟩,?_⟩
  intro k l
  rw [b,←chart_pos];exact d k l

theorem earlier {u : Nat} {p : Point} (a : Record s t r o) (b : Record s u r p)
    (l : Bight.level r o<Bight.level r p) : t<u := by
  by_cases e : t=u
  · rw [←a.endAt,←b.endAt,e] at l;omega
  apply Nat.lt_of_not_ge
  intro q
  have v := a.past u (by omega)
  rw [b.endAt] at v;omega

#print axioms upward
#print axioms arrival
#print axioms Unbounded.record
#print axioms earlier
end LangtonsAnt.Pigment.Cairn

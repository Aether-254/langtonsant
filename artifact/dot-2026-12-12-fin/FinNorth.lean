import FinReach

/-!
# An unaligned first record immediately forces an aligned one

The unaligned first hit is a fresh northward arrival. Its white
right turn gives the next higher level one update later. This
step cannot be inferred from a non-first northward visit.
-/
namespace LangtonsAnt.Pigment.FinReach
open Palette Inlet Tack
open Cairn (chart chart_pos)
set_option maxHeartbeats 770000
variable {f : FiniteState} {r : Direction} {o : Point} {s : State}
  {t j v : Nat} {H : Int}

theorem north (a : H%2=axisParity s) (w : weight (run s j).pos<H)
    (x : H≤weight (run s (j+1)).pos) :
    (run s (j+1)).dir=.north ∧ weight (run s (j+1)).pos=H := by
  have y := (axisParity_run s (j+1)).trans a.symm
  have eq : weight (run s (j+1)).pos=H := by
    have v : weight (run s (j+1)).pos≤weight (run s j).pos+1 := by
      rw [←move_into s j]
      cases (run s (j+1)).dir <;> simp only [weight,move] <;> omega
    omega
  refine ⟨?_,eq⟩
  unfold axisParity at y
  rw [eq] at y
  rw [←move_into s j] at eq
  cases d : (run s (j+1)).dir <;> rw [d] at eq y <;>
    first | rfl | (simp only [Direction.horizontal,move,weight,↓reduceIte,Bool.false_eq_true] at w eq y;omega)

theorem first_white (b : 2*(radius f:Int)<H)
    (p : ∀ i<t, Bight.level r (run f.toState i).pos<H)
    (w : H≤Bight.level r (run f.toState t).pos) :
    readColor (chart f.toState r) t=false := by
  rw [chart,rotate_readColor,readColor,board_unchanged_of_avoids]
  · exact decide_eq_false (Bight.absent (r:=r) (o:=(run f.toState t).pos) (by omega)
      (Int.le_refl _))
  intro i l e
  have x := p i l
  rw [e] at x
  omega

theorem forward (b : 2*(radius f:Int)<H)
    (a : H%2=axisParity (chart f.toState r))
    (h : H≤Bight.level r (run f.toState v).pos) :
    ∃ k, k≤v+1 ∧ H+1≤Bight.level r (run f.toState k).pos := by
  obtain ⟨t,x,p⟩ := exists_first_nat
    (fun i => H≤Bight.level r (run f.toState i).pos) ⟨v,h⟩
  have m : t≤v := Nat.le_of_not_lt (fun l => p v l h)
  have w := first_white b (fun i l => Int.lt_of_not_ge (p i l)) x
  rw [←chart_pos] at x
  cases t with
  | zero => rw [run_zero] at x;have g := floor f r;omega
  | succ j =>
    obtain ⟨d,e⟩ := north a (by rw [chart_pos];exact Int.lt_of_not_ge (p j (by omega))) x
    refine ⟨j+1+1,by omega,?_⟩
    rw [←chart_pos,←move_into,←turn_into,d,w,show turn false .north=.east by rfl]
    simp only [move,weight] at e ⊢
    omega

#print axioms north
#print axioms first_white
#print axioms forward
end LangtonsAnt.Pigment.FinReach

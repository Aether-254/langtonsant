import PassageEnvelope

/-!
# Opposite excursions share a single horizontal budget

The second copy of a cut is expressed in the frame turned through 180°.
At most one side can be charged on a given step, and the inward steps
on both sides reduce the same potential. Neither family need be consecutive.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay

private def outward (u : State) (A : Int) : Nat :=
  if u.dir=.east ∧ A≤u.pos.1 then 1 else 0

private def tiltCost (u : State) : Nat := if u.dir.horizontal then 0 else 1

private def outside (u : State) (A B : Int) : Nat :=
  (u.pos.1+1-A).toNat+(-u.pos.1+1-B).toNat

private theorem outward_step (s : State) (A : Int) (n : Nat) {xs : List Int}
    (hx : xs.Nodup) (ha : ∀ X ∈ xs, A≤X) :
    total s (n+1) xs ≤ total s n xs + outward (run s (n+1)) A := by
  unfold outward
  split
  · have ht := total_step s n xs hx
    split at ht <;> omega
  · next he =>
    rw [Nat.add_zero]
    apply Nat.le_of_eq
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro X hX
    have h : ¬Crossing X s n := by
      intro hc
      obtain ⟨hp,hd⟩ := crossing_pose hc
      exact he ⟨hd,by rw [hp];exact ha X hX⟩
    rw [stack,ite_eq_right (fun h' => h ⟨Int.not_le.mpr h'.1,h'.2⟩)]

private theorem outward_tick (u : State) {A B : Int} (h : 2≤A+B) :
    4*(outward (step u) A+outward (rotateState .south (step u)) B)+
      tiltCost (step u)+2*outside u A B ≤
      1+tiltCost u+2*outside (step u) A B := by
  cases hd : u.dir <;> cases hc : u.board u.pos <;>
    simp [step,turn,tiltCost,move,Direction.horizontal,Direction.right,Direction.left,hd,hc,
      outside,outward,rotateState,rotateDir,rotatePoint] <;>
    (try split) <;> omega

/-- Simultaneous flux across east-facing cuts X≥A and west-facing cuts
x=−Y, Y≥B. The lists are indexed positively in their respective frames. -/
theorem opposite_flux (s : State) {A B : Int} (h : 2≤A+B) (N : Nat)
    {xs ys : List Int} (hx : xs.Nodup) (hy : ys.Nodup)
    (ha : ∀ X ∈ xs, A≤X) (hb : ∀ Y ∈ ys, B≤Y) :
    4*(total s N xs + total (rotateState .south s) N ys) ≤
      N+1+2*(reach s A N+reach (rotateState .south s) B N) := by
  suffices 4*(total s N xs + total (rotateState .south s) N ys)+tiltCost (run s N) ≤
      N+1+2*outside (run s N) A B by
    unfold reach
    rw [rotate_run]
    exact Nat.le_trans (Nat.le_add_right _ _) this
  induction N with
  | zero =>
    have ht := total_le s 0 xs hx
    have hw := total_le (rotateState .south s) 0 ys hy
    unfold tiltCost;split <;> omega
  | succ n ih =>
    have ht := outward_step s A n hx ha
    have hw := outward_step (rotateState .south s) B n hy hb
    rw [rotate_run] at hw
    have hc := outward_tick (run s n) h
    rw [←run_succ] at hc
    omega

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.opposite_flux

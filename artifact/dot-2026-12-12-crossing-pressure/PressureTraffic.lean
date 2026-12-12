import MouthOccupation

/-!
# Counting vertical incidences in the upper half-plane

Every crossing at the base cut accounts for one upper-side endpoint.
Crossings at higher cuts account for two. Two vertical moves never
share a time index, so the only extra allowance is the final endpoint.
-/

namespace LangtonsAnt.Mouth
open StripFour (cross move_y moves_horizontally heading_step traffic)

noncomputable section
open scoped Classical

def entered (Y : Int) (s : State) : Nat :=
  if Y≤s.pos.2 ∧ s.dir.horizontal=false then 1 else 0

private def interior (Y : Int) (m : Nat) (s : State) : Nat :=
  if (step s).pos.2≠s.pos.2 ∧
      Y≤s.pos.2 ∧ Y≤(step s).pos.2 ∧ s.pos.2≤Y+m ∧ (step s).pos.2≤Y+m
    then 1 else 0

private theorem traffic_step (Y : Int) (m : Nat) (s : State) (n : Nat) :
    traffic 0 Y s (n+1) m = traffic 0 Y (step s) n m + interior Y m s := by
  have := move_y s
  induction m with
  | zero =>
    rw [traffic,traffic,interior]
    split <;> omega
  | succ m ih =>
    rw [traffic,traffic,ih,StripFour.word]
    unfold interior
    split <;> split <;> split <;> (try rw [List.length_cons]) <;>
      (try unfold cross at *) <;> omega

private theorem incidence (Y : Int) (m : Nat) (s : State) :
    2 * interior Y m s + delta Y s + entered Y s ≤
      (if Y≤s.pos.2 then 1 else 0) + entered Y (step s) := by
  unfold entered interior delta
  rw [heading_step]
  cases hd : s.dir.horizontal with
  | false =>
    have he := moves_horizontally hd
    simp [he,cross]
    split <;> omega
  | true =>
    have hv : (step s).pos.2=s.pos.2+1 ∨ (step s).pos.2=s.pos.2-1 := by
      cases hh : s.dir <;> cases hc : s.board s.pos <;>
        simp [step,hh,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at hd ⊢
    simp only [Bool.not_true,Bool.true_eq_false,and_false,↓reduceIte,and_true]
    split <;> split <;> split <;> split <;> simp only [cross] at * <;> omega

theorem vertical_balance (Y : Int) (m : Nat) (s : State) (n : Nat) :
    2 * traffic 0 Y s n m + crossings Y s n + entered Y s ≤ upper Y s n + 1 := by
  induction n generalizing s with
  | zero =>
    have : entered Y s≤1 := by unfold entered; split <;> omega
    have ht : traffic 0 Y s 0 m=0 := by
      clear this
      induction m with
      | zero => rfl
      | succ m ih => rw [traffic,ih]; rfl
    rw [ht]
    have hz : crossings Y s 0=0 := rfl
    omega
  | succ n ih =>
    have ht := ih (step s)
    have hi := incidence Y m s
    unfold upper at ht ⊢
    rw [traffic_step,crossings_step,tally_step]
    by_cases he : Y≤s.pos.2 <;> simp only [he,↓reduceIte] at hi ⊢ <;> omega

end
end LangtonsAnt.Mouth

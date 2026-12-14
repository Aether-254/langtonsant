import PassageRate

/-!
# Eastbound flux on a clipped half-line

Charge a selection of cuts simultaneously, counting a horizontal step only
when it changes the distance inside the fresh half-line. The resulting
boundary correction depends on the *final* reach but not on the starting
distance west of the fresh region. No periodicity assumption is needed.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay

private def extra (u : State) : Nat := if u.dir.horizontal then 0 else 1

private theorem clipped_tick (u : State) (A : Int) :
    4*(if (step u).dir=.east ∧ A≤(step u).pos.1 then 1 else 0)+extra (step u)+
        2*(u.pos.1+1-A).toNat ≤
      1+extra u+2*((step u).pos.1+1-A).toNat := by
  cases hd : u.dir <;> cases hc : u.board u.pos <;>
    simp [step,turn,extra,move,Direction.horizontal,Direction.right,Direction.left,hd,hc] <;>
    (try split) <;> omega

private theorem clipped_step (s : State) (A : Int) (n : Nat) (xs : List Int)
    (hx : xs.Nodup) (ha : ∀ X ∈ xs, A≤X) :
    total s (n+1) xs ≤ total s n xs+
      if (run s (n+1)).dir=.east ∧ A≤(run s (n+1)).pos.1 then 1 else 0 := by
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
      exact he ⟨hd,by rw [hp]; exact ha X hX⟩
    rw [stack,ite_eq_right (fun h' => h ⟨Int.not_le.mpr h'.1,h'.2⟩)]

/-- All eastbound entries among any distinct cuts in a right half-line.
The additive unit is unnecessary for horizontal initial headings. -/
theorem clipped_flux {s : State} {A : Int} (N : Nat)
    {xs : List Int} (hx : xs.Nodup) (ha : ∀ X ∈ xs, A≤X) :
    4*total s N xs+2*reach s A 0 ≤ N+(if s.dir.horizontal then 0 else 1)+2*reach s A N := by
  suffices 4*total s N xs+2*reach s A 0+extra (run s N) ≤ N+extra s+2*reach s A N by
    exact Nat.le_trans (Nat.le_add_right _ _) this
  induction N with
  | zero =>
    have ht := total_le s 0 xs hx
    rw [run,reach,run]
    omega
  | succ n ih =>
    have ht := clipped_step s A n xs hx ha
    have hc := clipped_tick (run s n) A
    rw [← run_succ] at hc
    unfold reach at *
    omega

/-- A depth threshold on a whole family of cuts pays the same flux. -/
theorem clipped_depth {s : State} {A : Int} {N k : Nat}
    {xs : List Int} (hx : xs.Nodup)
    (ha : ∀ X ∈ xs, A≤X ∧ k≤(stack X s N).length) :
    4*k*xs.length ≤ N+1+2*reach s A N := by
  have ht := clipped_flux (s := s) N hx (fun X hX => (ha X hX).1)
  have hc : k*xs.length ≤ total s N xs := by
    clear ht hx
    induction xs with
    | nil => simp [total]
    | cons X xs ih =>
      have h := ih (fun Y hY => ha Y (List.mem_cons_of_mem X hY))
      have he := (ha X (by simp)).2
      rw [List.length_cons,Nat.mul_succ]
      simp only [total,List.map_cons,List.sum_cons] at *
      omega
  rw [Nat.mul_assoc]
  split at ht <;> omega

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.clipped_flux
#print axioms LangtonsAnt.FinitePassage.clipped_depth

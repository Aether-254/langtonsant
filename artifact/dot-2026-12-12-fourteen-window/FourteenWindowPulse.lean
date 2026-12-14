import FourteenWindowPairs

/-!
# Direction and chronology at a forced rim visit

Only the two neighboring odd lambda levels matter. The odd guard is
extended by one level on the left so that even its leftmost beam has
both neighbors. There is no global strip assumption.
-/
namespace LangtonsAnt.Fourteen.Window
set_option maxHeartbeats 0

variable {s : State} {B X : Int} {q N j k : Nat}

def OuterGuard (q : Nat) (X B : Int) (s : State) (N : Nat) : Prop :=
  ∀ i≤N, ∀ j : Nat, j<q+5 → lambda (run s i).pos=2*X-B-9+2*(j:Int) →
    B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16

theorem OuterGuard.shrink (G : OuterGuard q X B s N) :
    ∀ i≤N, ∀ j : Nat, j<q+4 → lambda (run s i).pos=Rail X B j →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16 := by
  intro i hi m hm he
  unfold Rail at he
  exact G i hi (m+1) (by omega) (by omega)

private theorem neighbors (G : OuterGuard q X B s N)
    (hj : j<q+4) (i : Nat) (hi : i≤N)
    (he : lambda (run s i).pos=Beam X B j-1 ∨ lambda (run s i).pos=Beam X B j+1) :
    B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16 := by
  unfold Beam at he
  rcases he with h|h
  · exact G i hi j (by omega) (by omega)
  · exact G i hi (j+1) (by omega) (by omega)

private theorem increment (s : State) :
    weight (step s).pos=weight s.pos+dHeight (step s).dir := by
  change weight (move s.pos (step s).dir)=_
  cases (step s).dir <;> simp [move,weight,dHeight] <;> omega

private theorem offset (s : State) (k : Nat) :
    lambda (run s (k+1)).pos=lambda (run s k).pos-1 ∨
    lambda (run s (k+1)).pos=lambda (run s k).pos+1 := by
  rw [run_succ,change_step]
  cases (step (run s k)).dir <;> simp [dLambda] <;> omega

/-- An interior visit to an even rim reads white. This local statement
also fixes the turn and the exact earlier and later
neighboring lambda values, rather than just the color of the read. -/
theorem pulse (G : OuterGuard q X B s N) (ha : (B+1)%2=axisParity s)
    (hj : j<q+4) (hk : k+1<N)
    (atLevel : lambda (run s (k+1)).pos=Beam X B j)
    (rim : weight (run s (k+1)).pos=B ∨ weight (run s (k+1)).pos=B+16) :
    readColor s (k+1)=false ∧
    ((weight (run s (k+1)).pos=B ∧ (run s (k+1)).dir=.west ∧
      (run s (k+1+1)).dir=.north ∧
      lambda (run s k).pos=Beam X B j+1 ∧ lambda (run s (k+1+1)).pos=Beam X B j-1 ∧
      weight (run s k).pos=B+1 ∧ weight (run s (k+1+1)).pos=B+1) ∨
     (weight (run s (k+1)).pos=B+16 ∧ (run s (k+1)).dir=.east ∧
      (run s (k+1+1)).dir=.south ∧
      lambda (run s k).pos=Beam X B j-1 ∧ lambda (run s (k+1+1)).pos=Beam X B j+1 ∧
      weight (run s k).pos=B+15 ∧ weight (run s (k+1+1)).pos=B+15)) := by
  have ho := offset s k
  have ho' := offset s (k+1)
  have prev := neighbors G hj k (by omega) (by omega)
  have post := neighbors G hj (k+1+1) (by omega) (by omega)
  have hh : (run s (k+1)).dir.horizontal=true := by
    have h := ha.trans (axisParity_run s (k+1)).symm
    unfold axisParity at h
    cases hd : (run s (k+1)).dir.horizontal
    · rw [hd] at h
      simp only [Bool.false_eq_true,↓reduceIte] at h
      omega
    · rfl
  have before := increment (run s k)
  have after := increment (run s (k+1))
  have left := change_step (run s k)
  have right := change_step (run s (k+1))
  rw [←run_succ] at before left after right
  have next : (run s (k+1+1)).dir = turn (readColor s (k+1)) (run s (k+1)).dir := rfl
  rw [next] at right after ⊢
  cases hd : (run s (k+1)).dir <;> cases hc : readColor s (k+1) <;>
    simp only [hd,hc,Direction.horizontal,turn,Direction.left,Direction.right,
      dHeight,dLambda,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      true_and,false_and] at hh before after left right ⊢ <;> omega

#print axioms pulse

end LangtonsAnt.Fourteen.Window

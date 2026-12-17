import ForelandProfile

/-!
# Restarting at a running maximum

A new record may be above marks that were actually queried
and still below some untouched initial ink. Only the former
marks and flips in the elapsed prefix matter to Below.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem Below.prefix (z : Below F s N) (l : i≤N) : Below F s i :=
  fun k v x => z k (by omega) x

theorem Below.restart (z : Below F s N) (l : j≤N)
    (b : F s.pos≤height F s j)
    (peak : ∀ i<j, height F s i≤height F s j) :
    Below F (run s j) (N-j) := by
  intro i v g
  change height F (run s j) i≤height F s j
  unfold height at *
  rw [←run_add] at g ⊢
  apply Int.le_of_not_gt
  intro d
  have w : ∀ k<j, (run s k).pos≠(run s (j+i)).pos := by
    intro k e t
    have h := peak k e
    rw [t] at h;omega
  rw [board_unchanged_of_avoids _ _ _ w] at g
  have u := z (j+i) (by omega) g
  unfold height at u
  omega

theorem maximum (F : Point → Int) (s : State) (i : Nat) :
    ∃ k≤i, ∀ j≤i, height F s j≤height F s k := by
  induction i with
  | zero =>
    exact ⟨0,by omega,fun j l => by rw [show j=0 by omega];omega⟩
  | succ i ih =>
    obtain ⟨k,l,y⟩ := ih
    by_cases v : height F s (i+1)≤height F s k
    · refine ⟨k,by omega,?_⟩
      intro j h
      by_cases e : j=i+1
      · rw [e];exact v
      exact y _ (by omega)
    refine ⟨i+1,by omega,?_⟩
    intro j h
    by_cases e : j=i+1
    · rw [e];omega
    have m := y j (by omega)
    omega

#print axioms Below.prefix
#print axioms Below.restart
#print axioms maximum
end LangtonsAnt.Foreland

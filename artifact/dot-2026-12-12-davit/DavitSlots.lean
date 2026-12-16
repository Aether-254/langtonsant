import WakeReverse

/-!
# Four named query slots cap a site's visit count

The candidate slots need not be sorted or distinct. The
half-open count includes the current read on a successor step.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

private def used (a k : Nat) := if a<k then 1 else 0

private theorem add (a k : Nat) : used a (k+1)=used a k+(if a=k then 1 else 0) := by
  unfold used
  split <;> split <;> split <;> omega

theorem four {a b c d : Nat}
    (h : ∀ i<k, (run s i).pos=p → i=a ∨ i=b ∨ i=c ∨ i=d) : count s p k≤4 := by
  suffices count s p k≤used a k+used b k+used c k+used d k by
    have bound (x : Nat) : used x k≤1 := by unfold used;split <;> omega
    have u := bound a
    have v := bound b
    have w := bound c
    have y := bound d
    omega
  induction k with
  | zero => rw [count];omega
  | succ k ih =>
    have w := ih (fun i l => h i (by omega))
    rw [count_next,add,add,add,add,hit]
    split
    next e =>
      rcases h k (by omega) e with q|q|q|q
      · rw [ite_eq_left q.symm];omega
      · rw [ite_eq_left q.symm];omega
      · rw [ite_eq_left q.symm];omega
      rw [ite_eq_left q.symm];omega
    omega

#print axioms four
end LangtonsAnt.Pigment.Davit

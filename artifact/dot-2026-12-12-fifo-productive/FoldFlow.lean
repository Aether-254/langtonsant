import FoldMatch

/-!
# An open traffic ledger

No translation or complete signature is assumed. In any interval
of columns the total number E of east entries through time t satisfies
4E ≤ t + 2·(x(t)−x(0)), when the initial heading is horizontal. In
particular this charges all visited cuts together, not merely the
most recent one.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {X : Int} {i t : Nat}

theorem east_count_tick (s : State) (X : Int) (t : Nat) :
    eastCount s (t+1) X=eastCount s t X+
      if (run s (t+1)).dir=.east ∧ (run s (t+1)).pos.1=X then 1 else 0 := by
  split
  · next h =>
      rw [eastCount,entries_enter (pose_crossing h.1 h.2),List.length_append]
      rfl
  · next h =>
      have hc : ¬Crossing X s t := fun he =>
        h ⟨(crossing_pose he).2,congrArg Prod.fst (crossing_pose he).1⟩
      rw [eastCount,entries_skip hc,Nat.add_zero]

theorem east_count_mono (s : State) (X : Int) (hi : i≤t) :
    eastCount s i X≤eastCount s t X := by
  induction hi with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [east_count_tick];omega

theorem ledger_tick (s : State) (X : Int) (t k : Nat) :
    ledger s X (t+1) k=ledger s X t k+
      if (run s (t+1)).dir=.east ∧ X≤(run s (t+1)).pos.1 ∧
        (run s (t+1)).pos.1<X+k then 1 else 0 := by
  induction k with
  | zero =>
    rw [ledger,ledger,ite_eq_right (fun h => by omega)]
  | succ k ih =>
    rw [ledger,ledger,ih,east_count_tick,Int.natCast_succ]
    by_cases h : (run s (t+1)).dir=.east
    · simp only [h,true_and]
      split <;> split <;> split <;> omega
    simp [-run_succ,h]

private def extra (u : State) : Int := if u.dir.horizontal then 0 else 1

private theorem tick_cost (u : State) :
    4*(if (step u).dir=.east then (1:Int) else 0)+extra (step u)+2*u.pos.1 =
      1+extra u+2*(step u).pos.1 := by
  cases hd : u.dir <;> cases hc : u.board u.pos <;>
    simp [step,turn,extra,move,Direction.horizontal,Direction.right,Direction.left,hd,hc] <;>
    omega

private theorem open_cost (s : State) (X : Int) (t k : Nat) :
    4*(ledger s X t k:Int)+extra (run s t)+2*s.pos.1 ≤
      (t:Int)+extra s+2*(run s t).pos.1 := by
  induction t with
  | zero =>
    have he : ledger s X 0 k=0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [ledger,ih];rfl
    rw [he,run_zero]
    omega
  | succ t ih =>
    have hc := tick_cost (run s t)
    rw [ledger_tick,run_succ]
    split
    · next h => rw [ite_eq_left h.1] at hc;omega
    split at hc <;> omega

theorem ledger_bound (hd : s.dir.horizontal=true) (X : Int) (t k : Nat) :
    4*(ledger s X t k:Int)+2*s.pos.1 ≤ (t:Int)+2*(run s t).pos.1 := by
  have hh := open_cost s X t k
  unfold extra at hh
  rw [ite_eq_left hd] at hh
  split at hh <;> omega

#print axioms east_count_tick
#print axioms east_count_mono
#print axioms ledger_tick
#print axioms ledger_bound

end LangtonsAnt.FreshPieces.Fold

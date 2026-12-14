import GulfFive

namespace LangtonsAnt.OddTransit.Gulf

set_option maxHeartbeats 1500000

theorem checked_aligned (p : Bool) : safe (true,true) true p = true := by
  unfold safe
  rw [Shore.scan]
  cases p <;> simp only [Shore.pool,↓reduceIte,List.all_cons,List.all_nil,
    Bool.and_eq_true]
  all_goals repeat' apply And.intro
  all_goals decide +kernel

end LangtonsAnt.OddTransit.Gulf

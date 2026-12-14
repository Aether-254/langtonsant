import SparkGraph

/-!
# Kernel closure for the five labels

The empty prefix is trivial. Split by the first white to bound
the reduction cost of any one proof. This file imports only the
finite checker; none of the geometric arguments are dependencies.
-/
namespace LangtonsAnt.OddTransit.Spark
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem seal_false_a : scan false [.a] 4 = true := by decide +kernel
private theorem seal_false_b : scan false [.b] 4 = true := by decide +kernel
private theorem seal_false_c : scan false [.c] 4 = true := by decide +kernel
private theorem seal_false_d : scan false [.d] 4 = true := by decide +kernel
private theorem seal_false_zeta : scan false [.zeta] 4 = true := by decide +kernel

private theorem seal_true_a : scan true [.a] 4 = true := by decide +kernel
private theorem seal_true_b : scan true [.b] 4 = true := by decide +kernel
private theorem seal_true_c : scan true [.c] 4 = true := by decide +kernel
private theorem seal_true_d : scan true [.d] 4 = true := by decide +kernel
private theorem seal_true_zeta : scan true [.zeta] 4 = true := by decide +kernel

theorem sealed_scan : ∀ z : Bool, scan z [] 5 = true := by
  intro z
  rw [scan,Bool.and_eq_true]
  refine ⟨by cases z <;> decide, List.all_eq_true.mpr ?_⟩
  intro i hi
  simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hi
  cases z
  · rcases hi with rfl|rfl|rfl|rfl|rfl
    · rw [Bool.or_eq_true]; exact .inr seal_false_a
    · rw [Bool.or_eq_true]; exact .inr seal_false_b
    · rw [Bool.or_eq_true]; exact .inr seal_false_c
    · rw [Bool.or_eq_true]; exact .inr seal_false_d
    · rw [Bool.or_eq_true]; exact .inr seal_false_zeta
  · rcases hi with rfl|rfl|rfl|rfl|rfl
    · rw [Bool.or_eq_true]; exact .inr seal_true_a
    · rw [Bool.or_eq_true]; exact .inr seal_true_b
    · rw [Bool.or_eq_true]; exact .inr seal_true_c
    · rw [Bool.or_eq_true]; exact .inr seal_true_d
    · rw [Bool.or_eq_true]; exact .inr seal_true_zeta

end LangtonsAnt.OddTransit.Spark

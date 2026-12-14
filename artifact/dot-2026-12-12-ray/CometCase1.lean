import CometGraph

/-!
# Kernel verification of six active labels, upper-row flags (false,true)

The first white splits the finite test into six bounded reductions.
-/
namespace LangtonsAnt.OddTransit.Comet
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem head_1_a : scan (false,true) [.a] 5 = true := by decide +kernel

private theorem head_1_b : scan (false,true) [.b] 5 = true := by decide +kernel

private theorem head_1_c : scan (false,true) [.c] 5 = true := by decide +kernel

private theorem head_1_d : scan (false,true) [.d] 5 = true := by decide +kernel

private theorem head_1_zeta : scan (false,true) [.zeta] 5 = true := by decide +kernel

private theorem head_1_eta : scan (false,true) [.eta] 5 = true := by decide +kernel

theorem seal_1 : scan (false,true) [] 6 = true := by
  rw [scan]
  apply List.all_eq_true.mpr
  intro x hx
  simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Bool.or_eq_true]; exact .inr head_1_a
  · rw [Bool.or_eq_true]; exact .inr head_1_b
  · rw [Bool.or_eq_true]; exact .inr head_1_c
  · rw [Bool.or_eq_true]; exact .inr head_1_d
  · rw [Bool.or_eq_true]; exact .inr head_1_zeta
  · rw [Bool.or_eq_true]; exact .inr head_1_eta

end LangtonsAnt.OddTransit.Comet

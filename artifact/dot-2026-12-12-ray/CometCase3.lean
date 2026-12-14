import CometGraph

/-!
# Kernel verification of six active labels, upper-row flags (true,true)

The first white splits the finite test into six bounded reductions.
-/
namespace LangtonsAnt.OddTransit.Comet
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem head_3_a : scan (true,true) [.a] 5 = true := by decide +kernel

private theorem head_3_b : scan (true,true) [.b] 5 = true := by decide +kernel

private theorem head_3_c : scan (true,true) [.c] 5 = true := by decide +kernel

private theorem head_3_d : scan (true,true) [.d] 5 = true := by decide +kernel

private theorem head_3_zeta : scan (true,true) [.zeta] 5 = true := by decide +kernel

private theorem head_3_eta : scan (true,true) [.eta] 5 = true := by decide +kernel

theorem seal_3 : scan (true,true) [] 6 = true := by
  rw [scan]
  apply List.all_eq_true.mpr
  intro x hx
  simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Bool.or_eq_true]; exact .inr head_3_a
  · rw [Bool.or_eq_true]; exact .inr head_3_b
  · rw [Bool.or_eq_true]; exact .inr head_3_c
  · rw [Bool.or_eq_true]; exact .inr head_3_d
  · rw [Bool.or_eq_true]; exact .inr head_3_zeta
  · rw [Bool.or_eq_true]; exact .inr head_3_eta

end LangtonsAnt.OddTransit.Comet

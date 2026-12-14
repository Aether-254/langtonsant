import CometGraph

/-!
# Kernel verification of six active labels, upper-row flags (true,false)

The first white splits the finite test into six bounded reductions.
-/
namespace LangtonsAnt.OddTransit.Comet
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem head_2_a : scan (true,false) [.a] 5 = true := by decide +kernel

private theorem head_2_b : scan (true,false) [.b] 5 = true := by decide +kernel

private theorem head_2_c : scan (true,false) [.c] 5 = true := by decide +kernel

private theorem head_2_d : scan (true,false) [.d] 5 = true := by decide +kernel

private theorem head_2_zeta : scan (true,false) [.zeta] 5 = true := by decide +kernel

private theorem head_2_eta : scan (true,false) [.eta] 5 = true := by decide +kernel

theorem seal_2 : scan (true,false) [] 6 = true := by
  rw [scan]
  apply List.all_eq_true.mpr
  intro x hx
  simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Bool.or_eq_true]; exact .inr head_2_a
  · rw [Bool.or_eq_true]; exact .inr head_2_b
  · rw [Bool.or_eq_true]; exact .inr head_2_c
  · rw [Bool.or_eq_true]; exact .inr head_2_d
  · rw [Bool.or_eq_true]; exact .inr head_2_zeta
  · rw [Bool.or_eq_true]; exact .inr head_2_eta

end LangtonsAnt.OddTransit.Comet

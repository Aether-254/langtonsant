import CometGraph

/-!
# Kernel verification of six active labels, upper-row flags (false,false)

The first white splits the finite test into six bounded reductions.
-/
namespace LangtonsAnt.OddTransit.Comet
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem head_0_a : scan (false,false) [.a] 5 = true := by decide +kernel

private theorem head_0_b : scan (false,false) [.b] 5 = true := by decide +kernel

private theorem head_0_c : scan (false,false) [.c] 5 = true := by decide +kernel

private theorem head_0_d : scan (false,false) [.d] 5 = true := by decide +kernel

private theorem head_0_zeta : scan (false,false) [.zeta] 5 = true := by decide +kernel

private theorem head_0_eta : scan (false,false) [.eta] 5 = true := by decide +kernel

theorem seal_0 : scan (false,false) [] 6 = true := by
  rw [scan]
  apply List.all_eq_true.mpr
  intro x hx
  simp only [whites,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Bool.or_eq_true]; exact .inr head_0_a
  · rw [Bool.or_eq_true]; exact .inr head_0_b
  · rw [Bool.or_eq_true]; exact .inr head_0_c
  · rw [Bool.or_eq_true]; exact .inr head_0_d
  · rw [Bool.or_eq_true]; exact .inr head_0_zeta
  · rw [Bool.or_eq_true]; exact .inr head_0_eta

end LangtonsAnt.OddTransit.Comet

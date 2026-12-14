import DuetStats4
import DuetStats5
import DuetStats6
import DuetStats7

namespace LangtonsAnt.ExposedColumn.Duet.Certified

private theorem append_ok (l r : List Nat) (a : l.all stats = true) (b : r.all stats = true) :
    (l++r).all stats = true := by simp [List.all_append,a,b]

theorem stats_checked : group1.all stats = true :=
  append_ok group2 group3 (append_ok group4 group5 checked4 checked5)
    (append_ok group6 group7 checked6 checked7)

theorem stats_of_live {b : Nat} (hb : table.live.testBit b = true) :
    cost b ≤ 17 ∧ (cost b = 17 → b = 0x5688) ∧
    ∀ h : Nat, h≤14 → h%2=0 → usage b h ≤ quota h := by
  have chk := List.all_eq_true.mp stats_checked b ((live_iff b).mp hb)
  simp only [stats,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,
    beq_iff_eq] at chk
  refine ⟨chk.1.1,fun h => chk.1.2.resolve_left (fun hne => hne h),?_⟩
  intro h hh hp
  have hm : h ∈ [0,2,4,6,8,10,12,14] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  exact of_decide_eq_true (List.all_eq_true.mp chk.2 h hm)

#print axioms stats_of_live
end LangtonsAnt.ExposedColumn.Duet.Certified


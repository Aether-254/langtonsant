import TriCodes
import DuetPhysical

/-! Per-height limits and the two maximum-cost patterns. -/
namespace LangtonsAnt.ExposedColumn.Trio.Certified
open Duet.Certified (cost usage)

def quota : Nat → Nat
  | 4 | 14 => 1
  | 6 => 2
  | 8 | 12 => 3
  | 10 => 4
  | _ => 0

def statistics (b : Nat) : Bool :=
  decide (cost b ≤ 12) && (cost b != 12 || b == 0x5220 || b == 0x5fa0) &&
  decide (usage b 4 + usage b 6 ≤ 2) && decide (usage b 8 + usage b 10 ≤ 6) &&
  [0,2,4,6,8,10,12,14].all fun h => decide (usage b h ≤ quota h)

set_option maxRecDepth 4096
set_option maxHeartbeats 32000000

theorem stats_checked : codes.all statistics = true := by decide +kernel

theorem stats_of_live {b : Nat} (hb : table.permit.testBit b = true) :
    cost b ≤ 12 ∧ (cost b = 12 → b = 0x5220 ∨ b = 0x5fa0) ∧
    usage b 4 + usage b 6 ≤ 2 ∧ usage b 8 + usage b 10 ≤ 6 ∧
    ∀ h : Nat, h≤14 → h%2=0 → usage b h ≤ quota h := by
  have chk := List.all_eq_true.mp stats_checked b ((live_iff b).mp hb)
  simp only [statistics,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,
    beq_iff_eq] at chk
  refine ⟨chk.1.1.1.1,?_,chk.1.1.2,chk.1.2,?_⟩
  · intro he
    rcases chk.1.1.1.2 with (hne|h)|h
    · contradiction
    · exact .inl h
    · exact .inr h
  intro h hh hp
  have hm : h ∈ [0,2,4,6,8,10,12,14] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  exact of_decide_eq_true (List.all_eq_true.mp chk.2 h hm)

#print axioms stats_checked
#print axioms stats_of_live
end LangtonsAnt.ExposedColumn.Trio.Certified

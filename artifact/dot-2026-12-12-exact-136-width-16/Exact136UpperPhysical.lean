import Exact136SmallUpper
import Paired136ChartComplete
import Paired136CutBudgetBridge

namespace LangtonsAnt.RankPorts.Paired136CutBudget
open Packed ChartWork Wide136Sight

private theorem verified_upper136 :
    verify Paired136Spec.data 16 true 11 start=true := by
  rw [← plan_eq]
  exact Work.accept root_small136_upper_good

theorem no_consistent_width_sixteen_136 {w : Nat→Bool}
    (h : ConsistentWord 136 w) (hd : wordDrift 136 w=(2,-2)) : layerWidth 136 w ≠ 16 := by
  intro hs
  let u : WideWord := ⟨136,w,h,hd,horizon,by decide,0,h.period_pos⟩
  have hu : u.span=16 := by change (layerWidth 136 w).toNat=16; rw [hs]; rfl
  exact period136_width16_dead (Paired136Spec.certified_chart false) verified_upper136 u rfl rfl hu

#print axioms no_consistent_width_sixteen_136
end LangtonsAnt.RankPorts.Paired136CutBudget

import WideCoverage

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

theorem wide_span_of_checks
    (cheap : ∀ s, (WideSight.Query.mk s true).verify 7 start=true)
    (full : ∀ s, (WideSight.Query.mk s false).verify 13 start=true)
    {P : Nat} (hp : P≤132) {w : Nat→Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,-2)) :
    layerWidth P w≤13 := by
  have cover : WideSight.Cover := by
    apply WideSight.verified_cover
    · intro s
      cases s <;> decide +kernel
    · exact cheap
  let u : WideWord := ⟨P,w,h,hd,WideSight.horizon,hp,0,h.period_pos⟩
  have hn : u.span≤13 := WideSight.verified_span cover full u rfl
  change (layerWidth P w).toNat≤13 at hn
  omega

#print axioms wide_span_of_checks
end LangtonsAnt.RankPorts

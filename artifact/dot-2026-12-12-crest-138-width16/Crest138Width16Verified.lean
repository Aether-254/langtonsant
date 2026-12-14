import Crest138Width16AllJobs
import CrestWideReuse

namespace LangtonsAnt.RankPorts.Vault.Short138

theorem width16_excluded {r : Nat→Bool}
    (h : ConsistentWord 138 r) (hd : wordDrift 138 r=(3,-3)) :
    layerWidth 138 r≠16 :=
  width16_of_check (Work.accept root_138W16_good0) h hd

theorem width18_excluded_of_le146 {P : Nat} {r : Nat→Bool}
    (hP : P≤146) (h : ConsistentWord P r) (hd : wordDrift P r=(3,-3)) :
    layerWidth P r≠18 :=
  Reuse.width18_of_check (Work.accept root_138W16_good0) hP h hd

theorem width_le16_of_le146 {P : Nat} {r : Nat→Bool}
    (hP : P≤146) (h : ConsistentWord P r) (hd : wordDrift P r=(3,-3)) :
    layerWidth P r≤16 := by
  have hl := (Vault.width_at_most h hd hP).1
  have hh : 0≤layerWidth P r := by
    have ht := botLayer_le_topLayer (w:=r) h.pos_period
    unfold layerWidth
    omega
  obtain ⟨w,rfl,rfl,_,_⟩ := Vault.choose h hd false 0 hh
  have hspan := w.span_cast
  have hev := w.span_even
  have hNo := width18_excluded_of_le146 hP h hd
  unfold layerWidth at hl hNo ⊢
  omega

#print axioms width16_excluded
#print axioms width18_excluded_of_le146
#print axioms width_le16_of_le146
end LangtonsAnt.RankPorts.Vault.Short138

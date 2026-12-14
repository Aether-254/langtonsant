import VaultBottom

/-!
# Period is at least twice the span plus a fixed overhead

The seven upper and eight lower cuts cost a total of at least 65
whenever they are disjoint. Every remaining cut costs at least one.
The even span and the phase clock P ≡ 2 mod 4 recover two further
ticks. For periods at least 130 the same estimate is automatic when
the span is smaller than fifteen.
-/
namespace LangtonsAnt.RankPorts.Vault
variable {P : Nat} {r : Nat → Bool}

theorem clocks (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    P % 4 = 2 ∧ layerWidth P r % 2 = 0 := by
  have hw := botLayer_le_topLayer (w:=r) (P:=P) h.pos_period
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd true 0 (by unfold layerWidth;omega)
  have he := w.span_even
  unfold Word.span at he
  exact ⟨w.period,by unfold layerWidth at *;omega⟩

theorem overhead_14_of_check (hv : Floor.floorWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 14 ≤ layerWidth P r) : 2*layerWidth P r + 94 ≤ (P : Int) := by
  have := budget h hd (d:=7) (n:=7) (by omega)
  have := top_seven h hd (by omega)
  have := bottom_seven_of_check hv h hd (by omega)
  have := clocks h hd
  omega

theorem overhead_15_of_check (hv : Floor.floorWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 15 ≤ layerWidth P r) : 2*layerWidth P r + 102 ≤ (P : Int) := by
  have := budget h hd (d:=7) (n:=8) (by omega)
  have := top_seven h hd (by omega)
  have := bottom_eight_of_check hv h hd (by omega)
  have := clocks h hd
  omega

theorem overhead_of_minimum (hv : Floor.floorWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hp : 130 ≤ P) : 2*layerWidth P r + 102 ≤ (P : Int) := by
  by_cases hw : 15 ≤ layerWidth P r
  · exact overhead_15_of_check hv h hd hw
  · omega

end LangtonsAnt.RankPorts.Vault

import PressurePair
import WideOddTransit

/-! # Absolute pressure bounds in either wall-relative crossing convention -/
namespace LangtonsAnt.RankPorts.WideWord
open Pressure OddTransit Wall TwoCellDiagonal

variable (w : WideWord)

theorem cross_pressure (s : Bool) (d : Nat) :
    w.cross s d = Pressure.count w.P w.read (w.layerAt s d) (!s) := by
  rw [cross_count,Pressure.count,Spark.traffic,layerPhases,
    ← List.countP_eq_length_filter,List.countP_filter]
  apply List.countP_congr
  intro i _
  cases s <;> cases he : beta w.read i <;>
    simp [isCross,he]

theorem front_pressure (s : Bool) {d : Nat} (hd : 0 < d) (hw : d ≤ w.span) :
    w.cross s (d-1) = Pressure.count w.P w.read (w.layerAt s d) s := by
  have he : w.layerAt (!s) (w.span-d) = w.layerAt s d := by
    have := w.span_cast
    cases s <;> simp [layerAt] <;> omega
  rw [cross_opposite w s (n:=w.span-d) (by omega),cross_pressure,he,Bool.not_not]

theorem odd_pressure (s : Bool) {d : Nat} (he : d%2=0)
    (hf : Concentrated w.P w.read (w.layerAt s d) (!s)) :
    3*w.cross s d ≤ w.cross s (d+1)+2 ∧ w.cross s (d+1) ≤ 3*w.cross s d ∧
    4*w.cross s d ≤ visits w.P w.read (w.layerAt s (d+2))+3 ∧
    (w.cross s d%3=0 → 4*w.cross s d ≤ visits w.P w.read (w.layerAt s (d+2))+2) := by
  have ho : w.layerAt s d % 2 = 1 := by
    have := w.layerAt_parity s d
    simp [parity,odd,he] at this
    omega
  rw [cross_pressure,cross_pressure,show w.layerAt s (d+1) = w.layerAt s d+sign (!s) by
        cases s <;> simp [layerAt,sign] <;> omega,
    show w.layerAt s (d+2) = Light.neighbor (w.layerAt s d) (!s) by
        cases s <;> simp [layerAt,Light.neighbor] <;> omega]
  exact Pressure.odd_pressure w.ok w.drift ho hf

theorem even_pressure (s : Bool) {d : Nat} (he : d%2=1)
    (hf : Concentrated w.P w.read (w.layerAt s d) (!s)) :
    3*w.cross s d ≤ w.cross s (d+1) ∧ w.cross s (d+1) ≤ 3*w.cross s d + 2 ∧
    4*w.cross s d ≤ visits w.P w.read (w.layerAt s (d+2)) ∧
    (4*w.cross s d = visits w.P w.read (w.layerAt s (d+2)) → w.cross s d%3=0) := by
  have ho : w.layerAt s d % 2 = 0 := by
    have := w.layerAt_parity s d
    simpa [parity,odd,he] using this
  rw [cross_pressure,cross_pressure,show w.layerAt s (d+1) = w.layerAt s d+sign (!s) by
        cases s <;> simp [layerAt,sign] <;> omega,
    show w.layerAt s (d+2) = Light.neighbor (w.layerAt s d) (!s) by
        cases s <;> simp [layerAt,Light.neighbor] <;> omega]
  exact Pressure.even_pressure w.ok w.drift ho hf

private theorem pair_at (s : Bool) {d : Nat} (hd : 0 < d) (he : d%2=0) (hw : d+2 < w.span)
    (h₁ : w.cross s (d-1)+w.cross s d = 4)
    (h₂ : w.cross s (d+1)+w.cross s (d+2) = 4) :
    Flank w.P w.read (w.layerAt s d) s ∧ Flank w.P w.read (w.layerAt s (d+2)) (!s) := by
  have h₃ : visits w.P w.read (w.layerAt s d) = 4 := by
    rw [visits,←w.cross_pair s hd (by omega)]
    exact h₁
  have h₄ : visits w.P w.read (w.layerAt s (d+2)) = 4 := by
    rw [visits,←w.cross_pair s (by omega) (by omega)]
    exact h₂
  have := w.span_cast
  have hb := TwoCellDiagonal.botLayer_odd w.ok w.drift
  have ht := TwoCellDiagonal.topLayer_odd w.ok w.drift
  cases s
  · have hx : w.layerAt false (d+2) = w.layerAt false d +2 := by simp [layerAt];omega
    rw [hx] at h₄ ⊢
    apply four_pair w.ok w.drift _ _ _ h₃ h₄ <;> simp [layerAt] <;> omega
  · have hx : w.layerAt true d = w.layerAt true (d+2)+2 := by simp [layerAt];omega
    rw [hx] at h₃ ⊢
    apply And.symm
    apply four_pair w.ok w.drift _ _ _ h₄ h₃ <;> simp [layerAt] <;> omega

/-- Two consecutive minimal interior pairs require the exact inner
    crossing vector [3,1,1,3] and at least seven on either side.
    Each outer odd neighbor has at least ten visits. -/
theorem four_pressure (s : Bool) {d : Nat} (hd : 0 < d) (he : d%2=0) (hw : d+2 < w.span)
    (h₁ : w.cross s (d-1)+w.cross s d = 4)
    (h₂ : w.cross s (d+1)+w.cross s (d+2) = 4) :
    (7 ≤ w.cross s (d-2) ∧ w.cross s (d-2) ≤ 9) ∧
    w.cross s (d-1) = 3 ∧ w.cross s d = 1 ∧
    w.cross s (d+1) = 1 ∧ w.cross s (d+2) = 3 ∧
    (7 ≤ w.cross s (d+3) ∧ w.cross s (d+3) ≤ 9) ∧
    10 ≤ visits w.P w.read (w.layerAt s (d-2)) ∧
    10 ≤ visits w.P w.read (w.layerAt s (d+4)) := by
  obtain ⟨a,b⟩ := w.pair_at s hd he hw h₁ h₂
  have ha : w.cross s (d-1)=3 := by
    rw [w.front_pressure s hd (by omega)]
    exact a.outside
  have hb : w.cross s (d+2)=3 := by
    rw [w.cross_pressure]
    exact b.outside
  refine ⟨?_,ha,by omega,by omega,hb,?_,?_,?_⟩
  · have eq : w.layerAt s (d-1) = w.layerAt s d + sign s := by
      cases s <;> simp [layerAt,sign] <;> omega
    rw [show d-2=d-1-1 by omega,w.front_pressure s (by omega) (by omega),eq]
    exact a.following
  · have eq : w.layerAt s (d+3) = w.layerAt s (d+2) + sign (!s) := by
      cases s <;> simp [layerAt,sign] <;> omega
    rw [w.cross_pressure,eq]
    exact b.following
  · rw [show w.layerAt s (d-2) = Light.neighbor (w.layerAt s d) s by
      cases s <;> simp [layerAt,Light.neighbor] <;> omega]
    exact a.weight
  · rw [show w.layerAt s (d+4) = Light.neighbor (w.layerAt s (d+2)) (!s) by
      cases s <;> simp [layerAt,Light.neighbor] <;> omega]
    exact b.weight

end LangtonsAnt.RankPorts.WideWord

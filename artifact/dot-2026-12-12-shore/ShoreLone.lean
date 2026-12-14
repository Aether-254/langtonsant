import ShoreCount

/-! # A common transit lane leaves at most one visit in the other lane -/
namespace LangtonsAnt.OddTransit.Ray.Roster
open TwoCellDiagonal RankPorts.Pressure
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat} {b : Bool} (q : Roster P r t)

theorem common (hd : wordDrift P r = (2,-2)) (ha : q.align=false)
    (hi : i ∈ layerPhases P r t) (he : alpha r i=b ∨ beta r i=b)
    (hl : lane (wordPos r i) ≠ lane (wordPos r q.up)) : i ∈ q.extra b := by
  have h₁ := Light.lane_prior_eq q.wu_pre
  have h₂ := Light.lane_prior_eq q.wd_pre
  simp only [align,decide_eq_false_iff_not,Light.lane,Light.right,hd] at ha
  simp only [Light.lane,hd] at h₁ h₂
  have h₃ : (wordPos r q.down).1 % 2 = (wordPos r q.up).1 % 2 := by omega
  rcases q.touch hi he with hx|hx|hx|hx|hx
  · exact (hl (by rw [hx])).elim
  · exact (hl (by simp only [hx,lane,h₃])).elim
  · exact (hl (by simp only [hx,lane,←h₁])).elim
  · exact (hl (by simp only [hx,lane,←h₂,h₃])).elim
  · exact hx

theorem concentrated (hd : wordDrift P r = (2,-2)) (ha : q.align=false)
    (he : (q.extra b).length=0) : Concentrated P r t b := by
  refine ⟨lane (wordPos r q.up),?_⟩
  intro i hi h
  by_cases hx : lane (wordPos r i) = lane (wordPos r q.up)
  · exact hx
  · exact (List.ne_nil_of_mem (q.common hd ha hi h hx) (List.length_eq_zero_iff.mp he)).elim

theorem lone (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2)) (ha : q.align=false)
    (hi : i ∈ layerPhases P r t) (hj : j ∈ layerPhases P r t)
    (hli : lane (wordPos r i) ≠ lane (wordPos r q.up))
    (hlj : lane (wordPos r j) ≠ lane (wordPos r q.up)) : i=j := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  apply q.extra_unique h hz (q.common hd ha hi (.inr rfl) hli) (q.common hd ha hj (.inr rfl) hlj)
  have hl : lane (wordPos r i) = lane (wordPos r j) := by
    cases e : lane (wordPos r q.up) <;> simp [e] at hli hlj <;> simp [hli,hlj]
  apply (Light.same_lane_iff hz).mpr
  refine ⟨(mem_layerPhases.mp hj).2.trans (mem_layerPhases.mp hi).2.symm,?_⟩
  simp only [Light.lane,hd]
  by_cases hh : (wordPos r i).1 % 2 = 1 <;> simp [lane,hh] at hl <;> omega

end LangtonsAnt.OddTransit.Ray.Roster

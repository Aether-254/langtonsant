import ShoreGap
import CometPotential

/-!
# Square returns on short transit strands

In the two-lane score the same-class gap is eight. Exactly eight
forces opposite read colors, including when the two phases straddle
the period seam. Two consecutive links with opposite second steps
make this return both on the outer row and at the middle row.
-/

namespace LangtonsAnt.OddTransit.Shore
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {i j : Nat}

theorem same_score_step (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hi : i < P) (hj : j < P)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r i) (wordPos r j))
    (he : score P r i+8 = score P r j) :
    Drift.stableRank P r i+1=Drift.stableRank P r j := by
  have hj' := Drift.mem_classPhases.mpr ⟨hj,hc.symm⟩
  have hi' := Drift.mem_classPhases.mpr ⟨hi,hc.trans hc.symm⟩
  have hj'' := Drift.stableRank_lt_class_length rfl h.2.1 hj'
  rcases Nat.lt_trichotomy (Drift.stableRank P r i) (Drift.stableRank P r j) with ha|ha|ha
  · by_cases hb : Drift.stableRank P r i+1=Drift.stableRank P r j
    · exact hb
    obtain ⟨k,hk,hk'⟩ := Drift.stableRank_surjective_on_class (c:=wordPos r i)
      rfl h.2.1 (r:=Drift.stableRank P r i+1) (by omega)
    obtain ⟨lk,ck⟩ := Drift.mem_classPhases.mp hk
    have := score_gap h hd hi lk ck.symm (by omega)
    have := score_gap h hd lk hj (ck.trans hc) (by omega)
    omega
  · have := Drift.stableRank_injective_on_class rfl h.2.1 hi' hj' ha
    rw [this] at he;omega
  · have := score_gap h hd hj hi hc.symm ha
    omega

theorem switch_color (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hi : i < P) (hj : j < P) (ht : atRow r i = atRow r j)
    (hl : Light.lane P r i = Light.lane P r j) (he : score P r i+8 = score P r j) :
    r i ≠ r j := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have := same_score_step h hd hi hj ((same_lane_iff hz).mpr ⟨ht,hl⟩) he
  rw [Drift.consistentWord_stableRank_color h hi,Drift.consistentWord_stableRank_color h hj]
  by_cases hh : Drift.stableRank P r i%2=1 <;> simp [hh] <;> omega

end LangtonsAnt.OddTransit.Shore

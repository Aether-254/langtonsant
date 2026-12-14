import GulfGap

/-! # Opposite colors and incompatible paired returns for positive winding -/
namespace LangtonsAnt.OddTransit.Gulf
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {i j : Nat}

theorem same_score_step (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 0 < (wordDrift P r).1)
    (hi : i < P) (hj : j < P)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r i) (wordPos r j))
    (he : score P r i+4*(wordDrift P r).1 = score P r j) :
    Drift.stableRank P r i+1=Drift.stableRank P r j := by
  have hj' := Drift.mem_classPhases.mpr ⟨hj,hc.symm⟩
  have hi' := Drift.mem_classPhases.mpr ⟨hi,hc.trans hc.symm⟩
  have hj'' := Drift.stableRank_lt_class_length rfl h.2.1 hj'
  rcases Nat.lt_trichotomy (Drift.stableRank P r i) (Drift.stableRank P r j) with ha|ha|ha
  · by_cases hb : Drift.stableRank P r i+1=Drift.stableRank P r j
    · exact hb
    obtain ⟨k,mk,hk'⟩ := Drift.stableRank_surjective_on_class (c:=wordPos r i)
      rfl h.2.1 (r:=Drift.stableRank P r i+1) (by omega)
    obtain ⟨lk,ck⟩ := Drift.mem_classPhases.mp mk
    have := score_gap h hz hk hi lk ck.symm (by omega)
    have := score_gap h hz hk lk hj (ck.trans hc) (by omega)
    omega
  · have := Drift.stableRank_injective_on_class rfl h.2.1 hi' hj' ha
    rw [this] at he;omega
  · have := score_gap h hz hk hj hi hc.symm ha
    omega

theorem switch_color (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 0 < (wordDrift P r).1)
    (hi : i < P) (hj : j < P) (ht : atRow r i = atRow r j)
    (hl : Light.lane P r i = Light.lane P r j) (he : score P r i+4*(wordDrift P r).1 = score P r j) :
    r i ≠ r j := by
  have := same_score_step h hz hk hi hj ((same_lane_iff hz).mpr ⟨ht,hl⟩) he
  rw [Drift.consistentWord_stableRank_color h hi,Drift.consistentWord_stableRank_color h hj]
  by_cases hh : Drift.stableRank P r i%2=1 <;> simp [hh] <;> omega



theorem incompatible {m n : Nat} (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 0 < (wordDrift P r).1) (hi : i<P) (hj : j<P) (hm : m<P) (hn : n<P)
    (hb : predecessor P r j i) (hd : predecessor P r n m)
    (h₁ : score P r n = score P r i + 2*(wordDrift P r).1 - (P:Int))
    (h₂ : score P r j = score P r m + 2*(wordDrift P r).1 + (P:Int)) : False := by
  have := score_gap h hz hk hi hj hb.1 (by rw [← hb.2];omega)
  have := score_gap h hz hk hm hn hd.1 (by rw [← hd.2];omega)
  omega

end LangtonsAnt.OddTransit.Gulf

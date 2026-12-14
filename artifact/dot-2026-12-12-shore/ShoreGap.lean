import ShoreLast

/-! # Full four-tick rank separation in the two-lane score -/
namespace LangtonsAnt.OddTransit.Shore
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {i j : Nat}

private theorem horizontal_clock (r : Nat → Bool) (i : Nat) :
    (2 * (wordPos r i).1 -
      (if (inDir r i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos r i) (turn (r i) (inDir r i))).1 -
      (if (turn (r i) (inDir r i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir r i <;> cases hc : r i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega


theorem score_gap (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hi : i < P) (hj : j < P)
    (hc : Drift.SameClass (wordDrift P r) (wordPos r i) (wordPos r j))
    (hr : Drift.stableRank P r i < Drift.stableRank P r j) :
    score P r i + 8 ≤ score P r j := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  have ⟨ht,hl⟩ := (same_lane_iff hz).mp hc
  unfold atRow at ht
  unfold Light.lane at hl
  rw [hd] at hl
  have xi := horizontal_clock r i
  have xj := horizontal_clock r j
  rw [inDir_horizontal_eq,ht] at xi
  rw [inDir_horizontal_eq] at xj
  have hp := period_mod_four_eq_zero h hd
  have div (n : Int) : ((P : Int)*n)%4 = 0 := by
    rw [Int.mul_emod,show (P:Int)%4=0 by omega,Int.zero_mul];rfl
  have he := congrArg Prod.fst (Drift.sameClass_eq_add_scale hc)
  rw [hd] at hc he
  have ht' := (Drift.stableRank_lt_iff_stableTime_lt hd drift_two_negTwo_ne_zero hi hj hc).mp hr
  unfold Drift.stableTime at ht'
  have := div (Drift.lift (2,-2) (wordPos r i))
  have := div (Drift.lift (2,-2) (wordPos r j))
  simp only [addPoint,scalePoint,Int.sub_mul] at he
  have hs := congrArg (fun n => (P:Int)*n) he
  simp only [Int.mul_add,Int.mul_sub,←Int.mul_assoc] at hs
  unfold score
  rw [hd]
  omega

theorem extra_gap {t : Int} {b : Bool}
    (q : Ray.Roster P r t) (h : ConsistentWord P r) (hd : wordDrift P r = (2,-2))
    (hi : i ∈ q.extra b) (hj : j ∈ layerPhases P r t) (hb : r j=true)
    (hl : Light.lane P r i = Light.lane P r j) :
    score P r j + 8 ≤ score P r i := by
  have hz : layer (wordDrift P r) = 0 := by rw [hd];rfl
  obtain ⟨li,ei⟩ := mem_layerPhases.mp (q.eligible hi).1
  obtain ⟨lj,ej⟩ := mem_layerPhases.mp hj
  exact score_gap h hd lj li ((same_lane_iff hz).mpr ⟨ej.trans ei.symm,hl.symm⟩)
    (q.extra_after h hz hi hj hb hl)

end LangtonsAnt.OddTransit.Shore

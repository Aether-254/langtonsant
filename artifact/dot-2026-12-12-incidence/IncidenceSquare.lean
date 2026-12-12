import S121LayerCap

/-!
# A four-step exclusion at every depth

Look only at the sign of change in `layer`. If a local extremum of this
projected walk has non-extremal neighbours, the three intervening reads
all agree. The four edges form a first-return square. Its two endpoints
therefore read opposite colours, so exactly one endpoint is extremal.
All indices below are cyclic, even when the square crosses the word seam.
-/

namespace LangtonsAnt.S120.Incidence
open DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool}

def bend (w : Nat → Bool) (i : Nat) : Bool :=
  decide (layerDelta (inDir w i) ≠ layerDelta (outDir w i))

theorem bend_step (h : ConsistentWord P w) (hi : i < P) :
    (bend w i ≠ bend w (nextPhase P i)) ↔ w i = w (nextPhase P i) := by
  unfold bend outDir
  rw [inDir_nextPhase h.1 hi, outDir]
  cases inDir w i <;> cases w i <;> cases w (nextPhase P i) <;> decide

theorem uniform_square (d : Direction) (c : Bool) (p : Point) :
    UnitDiagonal.FirstReturn p [d, turn c d, turn c (turn c d), turn c (turn c (turn c d))] := by
  rw [UnitDiagonal.firstReturn_iff]
  obtain ⟨x, y⟩ := p
  cases d <;> cases c <;> refine ⟨?_, ?_⟩
  all_goals
    first
    | solve | simp [UnitDiagonal.walk, move, turn, Direction.left, Direction.right]
    | intro k h0 hk
      have hk4 : k < 4 := hk
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
        simp [UnitDiagonal.walk, move, Prod.ext_iff, turn, Direction.left, Direction.right] <;> omega

theorem isolated (h : ConsistentWord P w) (hi : i < P)
    (ha : bend w (prevPhase P i) = false)
    (hb : bend w i = true)
    (hc : bend w (nextPhase P i) = false) :
    bend w (prevPhase P (prevPhase P i)) ≠ bend w (nextPhase P (nextPhase P i)) := by
  have hp := prevPhase_lt hi
  have hpp := prevPhase_lt hp
  have hn := nextPhase_lt (i := i) h.pos_period
  have hnn := nextPhase_lt (i := nextPhase P i) h.pos_period
  have hpi := bend_step h hp
  rw [nextPhase_prevPhase hi] at hpi
  have e₁ := hpi.mp (by simp [ha, hb])
  have e₃ := (bend_step h hi).mp (by simp [hb, hc])
  let d := outDir w (prevPhase P (prevPhase P i))
  have hd₁ : outDir w (prevPhase P i) = turn (w i) d := by
    rw [outDir, e₁]
    exact congrArg (turn (w i)) (outDir_prevPhase h.1 hp).symm
  have hd₂ : outDir w i = turn (w i) (turn (w i) d) := by
    rw [outDir, ← outDir_prevPhase h.1 hi, hd₁]
  have hd₃ : outDir w (nextPhase P i) = turn (w i) (turn (w i) (turn (w i) d)) := by
    rw [outDir, ← e₃, inDir_nextPhase h.1 hi, hd₂]
  have rank := four_step_return_rank rfl h.2.1 hpp
    (nextPhase_prevPhase hp) (nextPhase_prevPhase hi) rfl rfl
    d _ _ _ rfl hd₁ hd₂ hd₃ (uniform_square d (w i))
  change Drift.stableRank P w (nextPhase P (nextPhase P i)) =
    Drift.stableRank P w (prevPhase P (prevPhase P i)) + 1 at rank
  have diff : w (prevPhase P (prevPhase P i)) ≠ w (nextPhase P (nextPhase P i)) := by
    rw [Drift.consistentWord_stableRank_color h hpp,
      Drift.consistentWord_stableRank_color h hnn, rank]
    intro eq
    have he := Bool.eq_iff_iff.mp eq
    simp only [decide_eq_true_eq] at he
    omega
  have hleft := bend_step h hpp
  rw [nextPhase_prevPhase hp] at hleft
  have hright := bend_step h hn
  rw [ha, e₁, e₃] at hleft
  rw [hc] at hright
  intro heq
  rw [heq] at hleft
  apply diff
  have three : ∀ a b c : Bool, (a = b ↔ b = c) → a = c := by decide
  exact three _ (w (nextPhase P i)) _ (hleft.symm.trans (ne_comm.trans hright))

end LangtonsAnt.S120.Incidence

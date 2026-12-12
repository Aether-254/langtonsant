import WhiteBarrier
import TwoCellDiagonalExtremal

/-!
An eastward obstruction is a two-sided obstruction by half-turn symmetry.
Combined with the unrestricted finite-set escape theorem, this proves
strip escape even without assuming any periodicity of the trajectory.
-/

namespace LangtonsAnt.WhiteBarrier

theorem escapes_strip {n : Nat} (hblock : BlocksEast n)
    (s : State) (hf : FiniteSupport s.board) (B : Int) :
    ∃ t, weight (run s t).pos < B ∨ B + n < weight (run s t).pos := by
  apply Classical.byContradiction
  intro h
  have hr : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B + n := by
    intro t
    have hh : ¬ (weight (run s t).pos < B ∨ B + n < weight (run s t).pos) :=
      fun he => h ⟨t, he⟩
    omega
  obtain ⟨E, hE⟩ := hblock s hf B hr
  have hs : ∀ t, -B - n ≤ weight (run (rotateState .south s) t).pos ∧
        weight (run (rotateState .south s) t).pos ≤ -B - n + n := by
    intro t
    have ht := hr t
    rw [rotate_run]
    simp only [rotateState, rotatePoint, weight] at ht ⊢
    omega
  obtain ⟨W, hW⟩ := hblock _ (finiteSupport_rotate hf .south) _ hs
  let cells := (List.range (E+W).toNat).flatMap fun (i : Nat) =>
    (List.range (n+1)).map fun (j : Nat) => ((i:Int)-W,B+(j:Int)-((i:Int)-W))
  obtain ⟨t,hn⟩ := escapes_finite_set s cells
  apply hn
  have he := hE t
  have hw := hW t
  have hy := hr t
  rw [rotate_run] at hw
  simp only [rotateState, rotatePoint, weight] at hy hw
  apply List.mem_flatMap.mpr
  refine ⟨((run s t).pos.1 + W).toNat, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨(weight (run s t).pos - B).toNat, ?_, ?_⟩
  · apply List.mem_range.mpr
    unfold weight
    omega
  · unfold weight
    apply Prod.ext <;> simp only <;> omega

theorem escapes_strip_after {n : Nat} (hblock : BlocksEast n)
    (s : State) (hf : FiniteSupport s.board) (B : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ (weight (run s t).pos < B ∨ B + n < weight (run s t).pos) := by
  obtain ⟨j,hj⟩ := escapes_strip hblock _ (finiteSupport_run s hf T) B
  exact ⟨T+j, by omega, by rw [run_add]; exact hj⟩

theorem consistent_strip_width {n : Nat} (hblock : BlocksEast n) {P : Nat}
    {w : Nat → Bool} (hc : ConsistentWord P w) (hd : layer (wordDrift P w) = 0) :
    (n : Int) < layerWidth P w := by
  obtain ⟨t,ht⟩ := escapes_strip hblock _ (wordRealization_finite P w) (botLayer P w)
  have hP := hc.pos_period
  rw [hc.realization_run hP] at ht
  let j := P * (2 * P) + t
  change weight (wordPos (repeatWord P w) j) < botLayer P w ∨
    botLayer P w + n < weight (wordPos (repeatWord P w) j) at ht
  have hlt := Nat.mod_lt j hP
  have hhi := layer_le_topLayer (w := w) hlt
  have hlo := botLayer_le_layer (w := w) hlt
  have hp : wordPos (repeatWord P w) (j % P) = wordPos w (j % P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hlt))
  have hv : (wordDrift P w).2 = -(wordDrift P w).1 := by
    unfold layer weight at hd
    omega
  rw [repeatWord_position hc.1, hp] at ht
  simp only [layerWidth, layer, weight, addPoint, scalePoint, hv, Int.mul_neg] at hhi hlo ht ⊢
  omega

end LangtonsAnt.WhiteBarrier

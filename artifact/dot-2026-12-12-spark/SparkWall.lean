import SparkCharge

/-!
# No loss at the two walls
-/

namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall Light
variable {P : Nat} {r : Nat → Bool}

theorem end_charge (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hw : 4 ≤ layerWidth P r) (b : Bool) :
    12 + send P r (row P r b 2) (!b) ≤
      2*(visits P r (row P r b 0)+visits P r (row P r b 2)) := by
  have hs : 6 ≤ visits P r (row P r b 0)+visits P r (row P r b 2) :=
    six h hz (lanes h hz) hw b
  by_cases he : 7 ≤ visits P r (row P r b 0)+visits P r (row P r b 2)
  · have := at_most P r (row P r b 2) (!b)
    omega
  have hz₀ : 0 < visits P r (row P r b 0) := by
    obtain ⟨j,hj,ej⟩ : ∃ j < P, layer (wordPos r j) = row P r b 0 := by
      cases b
      · simpa [row] using exists_botLayer_phase (w:=r) h.period_pos
      · simpa [row] using exists_topLayer_phase (w:=r) h.period_pos
    exact List.length_pos_of_mem (mem_layerPhases.mpr ⟨hj,ej⟩)
  suffices hf : FourLabel P r (row P r b 2) (!b) by
    rw [covered hf];omega
  rcases one_or_two h hz b with ⟨i,s⟩|h₂
  · exact Flint.singleton_inward s hw (by omega)
  · have hl : botLayer P r < row P r b 2 := by
      unfold layerWidth at hw; cases b <;> simp [row] <;> omega
    have hu : row P r b 2 < topLayer P r := by
      unfold layerWidth at hw; cases b <;> simp [row] <;> omega
    have ht : row P r b 2 % 2 = 1 := by
      have := topLayer_odd_of_layer_zero h hz
      have := botLayer_odd_of_layer_zero h hz
      cases b <;> simp [row] <;> omega
    unfold visits at *
    obtain ⟨z⟩ := extract h hz hl hu ht (by omega)
    exact ⟨z.face _⟩

end LangtonsAnt.OddTransit.Spark

import VaultPhysical
import DawnCertified

/-!
# Period-free transverse bounds for diagonal three-cell translation

The wall charges and large-span estimate do not use a previous period
lower bound. Only the small-span cases call the independent three-axis
clock. This also covers nonminimal periods and all four orientations.
-/
namespace LangtonsAnt.RankPorts.Vault
variable {P : Nat} {r : Nat → Bool}

theorem period_width (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3)) :
    4*layerWidth P r + 70 ≤ (P : Int) := by
  have hp := h.three_axis_lower (Or.inl (by rw [hd];decide))
  exact overhead_paired_of_minimum h hd (by omega)

theorem width_at_most (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hp : P ≤ 146) :
    layerWidth P r ≤ 18 ∧ (P ≤ 138 → layerWidth P r ≤ 16) := by
  have := period_width h hd
  have := clocks h hd
  omega

variable {s : State} {T : Nat} {v : Point}

theorem diagonal_range (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 3) (hy : v.2.natAbs = 3) :
    ∃ B W : Int, W%2 = 0 ∧ 4*W+70 ≤ P ∧ ∀ n, T ≤ n →
      B ≤ transverse v (run s n).pos ∧ transverse v (run s n).pos ≤ B+W := by
  have hp := h.three_axis_lower hf (Or.inl hx)
  exact physical_range (by omega) hf h (by omega) (by omega)

/-- Pairwise form with no auxiliary choice of strip. -/
theorem transverse_difference (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 3) (hy : v.2.natAbs = 3)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    4*(transverse v (run s i).pos - transverse v (run s j).pos)+70 ≤ P := by
  obtain ⟨B,W,_,hw,hb⟩ := diagonal_range hf h hx hy
  have := hb i hi
  have := hb j hj
  omega

theorem short_diagonal_range (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs = 3) (hy : v.2.natAbs = 3) (hp : P ≤ 146) :
    ∃ B W : Int, W ≤ 18 ∧ (P ≤ 138 → W ≤ 16) ∧ ∀ n, T ≤ n →
      B ≤ transverse v (run s n).pos ∧ transverse v (run s n).pos ≤ B+W := by
  obtain ⟨B,W,he,hw,hb⟩ := diagonal_range hf h hx hy
  exact ⟨B,W,by omega,by omega,hb⟩

end LangtonsAnt.RankPorts.Vault

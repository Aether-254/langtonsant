import AxialTree
import AxialSound
import ReadTail
import RecordThirtyFive

/-!
# Period 104 forces the standard drift and a primitive read period

No heading, strip width, growth, initial heading normalization or drift
direction is assumed. We do not prove existence of such a tail for every
finite initial board, or uniqueness of its word up to cyclic phase.
-/

namespace LangtonsAnt

theorem AxialScan.east_excluded {s : State} {T P : Nat}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P (4,0)) (hp : P ≤ 104) :
    False := by
  obtain ⟨a, k, m, n, hm, ha⟩ := launch_of_period hf h hp
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact verify_sound easy ha.supports
  · exact verify_sound early ha.supports

theorem HighwayFrom.four_axial_lower {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hv : FourCellAxialDrift v) : 108 ≤ P := by
  obtain ⟨d, hd⟩ : ∃ d, rotatePoint d v = (4,0) := by
    rcases hv with hh | hh
    · by_cases hx : v.1 = 4
      · exact ⟨.north, Prod.ext hx hh.2⟩
      · exact ⟨.south, Prod.ext (show -v.1 = 4 by omega) (show -v.2 = 0 by omega)⟩
    · by_cases hy : v.2 = 4
      · exact ⟨.east, Prod.ext hy (show -v.1 = 0 by omega)⟩
      · exact ⟨.west, Prod.ext (show -v.2 = 4 by omega) hh.1⟩
  have hr := h.rotate d
  rw [hd] at hr
  have hc := hr.x_clock
  dsimp only at hc
  apply Nat.le_of_not_gt
  intro hp
  exact AxialScan.east_excluded (finiteSupport_rotate hf d) hr (by omega)

theorem ConsistentWord.four_axial_lower {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w)
    (hv : FourCellAxialDrift (wordDrift P w)) : 108 ≤ P :=
  (h.realization_highway h.pos_period).four_axial_lower (wordRealization_finite P w) hv

theorem HighwayFrom.short_multiple_eight {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hp : 0 < P) (hu : P ≤ 105) (he : 8 ∣ P) : DiagonalDrift v := by
  have hb := h.short_drift hf hu
  have hx := h.x_clock
  have hy := h.y_clock
  have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_cases ht : v.1 = 0
    · exact .inr (fun hw => h.drift_ne_zero hp (Prod.ext ht hw))
    · exact .inl ht
  have htwo : ¬ TwoCellAxialDrift v := by
    intro hv
    have := (periodic_tail_twoCellAxial_mod_eight hf hp hv h).1
    omega
  have hfour : ¬ FourCellAxialDrift v := by
    intro hv
    have := h.four_axial_lower hf hv
    omega
  unfold driftL1 at hb
  unfold TwoCellAxialDrift at htwo
  unfold FourCellAxialDrift at hfour
  unfold DiagonalDrift
  omega

theorem HighwayFrom.period104_diagonal {s : State} {T : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hf : FiniteSupport s.board) : DiagonalDrift v :=
  h.short_multiple_eight hf (by decide) (by decide) (by decide)

theorem ConsistentWord.period104_diagonal {w : Nat → Bool} (h : ConsistentWord 104 w) :
    DiagonalDrift (wordDrift 104 w) :=
  (h.realization_highway (by decide)).period104_diagonal (wordRealization_finite 104 w)

theorem HighwayFrom.period104_reads_iff {s : State} {T Q : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hf : FiniteSupport s.board) :
    (∃ U, ∀ n, U ≤ n → readColor s (n+Q) = readColor s n) ↔ 104 ∣ Q :=
  h.read_period_of_diagonal104 (h.period104_diagonal hf)

theorem ConsistentWord.period104_least {w : Nat → Bool} (h : ConsistentWord 104 w) :
    RootWord.LeastReadPeriod 104 (repeatWord 104 w) := by
  refine ⟨by decide, RootWord.repeatWord_period _ _, ?_⟩
  intro q hq hr
  apply Nat.le_of_dvd hq
  apply ((h.realization_highway (by decide)).period104_reads_iff
    (wordRealization_finite 104 w)).mp
  refine ⟨0, ?_⟩
  intro n _
  rw [h.realization_reads (by decide), h.realization_reads (by decide)]
  exact hr n

theorem period104_iff_translates :
    Period104Conjecture ↔
      ∀ s : State, FiniteSupport s.board → ∃ T v, HighwayFrom s T 104 v := by
  constructor
  · intro h s hf
    obtain ⟨T,v,_,hh⟩ := h s hf
    exact ⟨T,v,hh⟩
  · intro h s hf
    obtain ⟨T,v,hh⟩ := h s hf
    exact ⟨T,v,hh.period104_diagonal hf,hh⟩

theorem period104_iff_reads :
    Period104Conjecture ↔ ∀ s : State, FiniteSupport s.board →
      ∃ T, ∀ n, T ≤ n → readColor s (n+104) = readColor s n := by
  rw [period104_iff_translates]
  simp only [highwayFrom_iff_reads]

end LangtonsAnt


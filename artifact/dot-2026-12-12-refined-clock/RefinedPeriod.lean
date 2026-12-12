import RefinedClock
import UnitDiagonal
import PeriodicWordRealization

/-!
# A uniform lower bound on translating periods

UnitDiagonal already excludes unit-diagonal drift for every finite-support
periodic orbit. Axis parity excludes unit axial drift. Combining these facts
with RefinedClock gives an unconditional lower bound on *every* positive
translating period, primitive or not.
-/

namespace LangtonsAnt.FrontClock.Refined

theorem linf_ge_two {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P v) :
    2 ≤ max v.1.natAbs v.2.natAbs := by
  have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    have he := hh.drift_ne_zero hP
    by_cases h : v.1 = 0
    · right; intro h'
      exact he (Prod.ext h h')
    · exact Or.inl h
  have hu : ¬ UnitDiagonal.UnitDiagonalDrift v :=
    fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hP hv hh
  unfold UnitDiagonal.UnitDiagonalDrift at hu
  obtain ⟨hp,hd⟩ := hh T (by omega)
  have he := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
  unfold axisParity weight at he
  rw [hp,hd] at he
  simp only at he
  omega

theorem universal_period_bound {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hP : 0 < P) (hh : HighwayFrom s T P v) :
    36 ≤ P := by
  have := period_ge_eighteen_linf hf hh
  have := linf_ge_two hf hP hh
  omega

theorem consistent_word_bound {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    36 ≤ P ∧ 18*max (wordDrift P w).1.natAbs (wordDrift P w).2.natAbs ≤ P := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact ⟨universal_period_bound hf h.period_pos hh,period_ge_eighteen_linf hf hh⟩

end LangtonsAnt.FrontClock.Refined

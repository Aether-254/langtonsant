import SignTraceGrid
import Period104Verified

/-!
# A one-way coincidence test for eventual standard translation

The existing period-104 theorem discharges its normalized diagonal
width obligation through RankedSpan. The hypotheses below do not
assume any width, drift, special heading or phase of the orbit.
-/

namespace LangtonsAnt.SignTrace.Grid.Classified

theorem width : Period104SpanBound := Period104Certified.checked_span

variable {s : State}

theorem period (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T v, HighwayFrom s T 104 v := by
  constructor
  · rintro ⟨T,v,_,h⟩
    exact ⟨T,v,h.1⟩
  rintro ⟨_,_,h⟩
  exact Period104Certified.standard_of_translation hf h

theorem forward (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T, Forward s T 104 :=
  (period hf).trans (finite_board hf 104).symm

theorem comparisons (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T, Carries s T 104 :=
  (period hf).trans (carries_iff hf 104).symm

theorem metric (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ T, Equal s s T (T+104) :=
  (period hf).trans (reset_period hf 104).symm

theorem not_standard (hf : FiniteSupport s.board) :
    ¬EventuallyStandard s ↔
    ∀ T, ∃ i j, T≤i ∧ i<j ∧ (run s i).pos=(run s j).pos ∧
      (run s (i+104)).pos≠(run s (j+104)).pos := by
  rw [forward hf]
  constructor
  · intro hn T
    apply Classical.byContradiction
    intro hh
    apply hn
    refine ⟨T,?_⟩
    intro i j hi hj he
    by_cases hl : i<j
    · exact Classical.byContradiction (fun h => hh ⟨i,j,hi,hl,he,h⟩)
    by_cases hr : j<i
    · exact Eq.symm (Classical.byContradiction (fun h => hh ⟨j,i,hj,hr,he.symm,h⟩))
    rw [show i=j by omega]
  rintro h ⟨T,hf⟩
  obtain ⟨i,j,hi,hj,he,hn⟩ := h T
  exact hn (hf i j hi (by omega) he)

theorem conjecture :
    HighwayConjecture ↔ ∀ s : State, FiniteSupport s.board → ∃ T, Forward s T 104 := by
  constructor
  · exact fun h s hf => (forward hf).mp (h s hf)
  exact fun h s hf => (forward hf).mpr (h s hf)

end LangtonsAnt.SignTrace.Grid.Classified

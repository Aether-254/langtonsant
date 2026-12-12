import RosterDictFinal
import WidthTenConjecture
import TenOdd
import TenDetect

namespace LangtonsAnt.WidthTen.Certified

open GeneratedDict FinitePassage

theorem timedRoster : TimedRight (RowAt rows size) budget :=
  timedRight_of_chunks (w := width) (by decide) allChunks

/-- The result of the complete generated kernel certificate, rotated to
either diagonal orientation. -/
theorem width_ten_classification {s : State}
    (hf : FiniteSupport s.board) (h : OrientedWidthTen s) : EventuallyStandard s :=
  captured_ten_standard_of_roster checkedRoster hf h

theorem span_eleven_standard {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (h : ∀ n, N ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+11) :
    EventuallyStandard s :=
  standard_of_eleven checkedRoster hf B N h

/-- A finite observed fresh rectangle, rather than any assumed future
confinement, suffices for the canonical southeast tail. -/
theorem finite_eleven_rectangle_standard {X B : Int} {s : State} {N : Nat}
    (hw : s.pos.1 < X) (hb : ClearBand s X B (B+11))
    (hg : RectangleGuard s X (X+222) B (B+11) N)
    (he : X+222 ≤ (run s N).pos.1) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  have hk : X + (budget:Int) + 5 = X+222 := by unfold budget; omega
  exact rectangle_eleven_standard checkedRoster
    timedRoster hw hb (by rwa [hk]) (by rwa [hk])

theorem conjecture_iff_speed_and_width :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → PositiveUpperSpeed s) ∧
      (∀ s : State, FiniteSupport s.board → PeriodicTail s → OrientedWidthTen s) :=
  highway_iff_speed_and_width_of_roster checkedRoster

theorem standard_iff_finite_window {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Window s budget :=
  standard_iff_window checkedRoster timedRoster hf

theorem conjecture_iff_finite_windows :
    HighwayConjecture ↔ ∀ s : State, FiniteSupport s.board → Window s budget :=
  conjecture_iff_windows checkedRoster timedRoster

theorem standard_iff_executable_window (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ r X B N, windowCheck s r budget X B N = true :=
  standard_iff_windowCheck checkedRoster timedRoster s

theorem standard_iff_detector (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, detectWindow s budget N = true :=
  standard_iff_detectWindow checkedRoster timedRoster s

theorem detector_dichotomy (s : FiniteState) :
    (∀ N, detectWindow s budget N = false) ∨
      (∃ M, ∀ N, M ≤ N → detectWindow s budget N = true) :=
  detectWindow_dichotomy checkedRoster timedRoster s

private theorem finiteState_of_support {s : State} (hf : FiniteSupport s.board) :
    ∃ a : FiniteState, a.toState = s := by
  obtain ⟨cells,hc⟩ := hf
  let a : FiniteState := ⟨cells.filter s.board,s.pos,s.dir⟩
  refine ⟨a,?_⟩
  have hb : a.toState.board = s.board := by
    funext p
    change decide (p ∈ cells.filter s.board) = s.board p
    cases hp : s.board p with
    | false => simp [List.mem_filter,hp]
    | true => simp [List.mem_filter,hp,hc p hp]
  cases s
  simp only [a,FiniteState.toState] at hb ⊢
  rw [hb]

/-- Under the checked finite reduction, proving that the *automatic* window
detector eventually succeeds for every finite configuration is exactly the
general highway conjecture. This does not assert detector termination. -/
theorem conjecture_iff_detector :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, detectWindow s budget N = true := by
  constructor
  · intro h s
    exact (standard_iff_detector s).1 (h s.toState s.finiteSupport)
  · intro h s hf
    obtain ⟨a,rfl⟩ := finiteState_of_support hf
    exact (standard_iff_detector a).2 (h a)

#print axioms width_ten_classification
#print axioms span_eleven_standard
#print axioms finite_eleven_rectangle_standard
#print axioms conjecture_iff_speed_and_width
#print axioms standard_iff_finite_window
#print axioms conjecture_iff_finite_windows
#print axioms standard_iff_executable_window
#print axioms standard_iff_detector
#print axioms detector_dichotomy
#print axioms conjecture_iff_detector
end LangtonsAnt.WidthTen.Certified

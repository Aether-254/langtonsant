import FootprintFinal
import FootprintDetector
import FootprintGap

namespace LangtonsAnt.WidthTen.Certified
open GeneratedDict

/-- The universal remaining conjecture is precisely acceptance by the
short detector, testing only a 13-column first-passage advance. -/
theorem conjecture_iff_detector_thirteen :
    HighwayConjecture ↔ ∀ s : FiniteState, ∃ N, detectWindow s 8 N = true :=
  conjecture_iff_short_detector checkedRoster timedRoster checkedFootprint

theorem standard_iff_detector_thirteen (s : FiniteState) :
    EventuallyStandard s.toState ↔ ∃ N, detectWindow s 8 N = true :=
  short_detector_iff checkedRoster timedRoster checkedFootprint s

theorem nonstandard_thirteen_column_gap {X : Int} {s : State} {N : Nat}
    (hw : s.pos.1 < X) (hb : ∀ p : Point, X ≤ p.1 → s.board p = false)
    (he : X+13 ≤ (run s N).pos.1)
    (hn : ¬∃ T, StandardHighwayFrom s T (2,-2)) :
    ∃ i j, Seen s X (X+13) N i ∧ Seen s X (X+13) N j ∧
      weight (run s i).pos+12 ≤ weight (run s j).pos := by
  have hcap : 0 ≤ (9:Int) := by decide
  have hk : X+(9:Int)+4=X+13 := by omega
  have hg := nonstandard_gap_of_footprint checkedRoster timedRoster checkedFootprint hcap hw hb
    (show X+(9:Int)+4 ≤ (run s N).pos.1 by rwa [hk]) hn
  rwa [hk] at hg

#print axioms conjecture_iff_detector_thirteen
#print axioms standard_iff_detector_thirteen
#print axioms nonstandard_thirteen_column_gap

end LangtonsAnt.WidthTen.Certified

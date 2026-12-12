import TwelveDataFinal
import TwelveAdvance
import SpanTwelveClosure
import SpanThirteenConsequences

namespace LangtonsAnt.Twelve.Certified
open Subband.ProjectedControl

/-- A complete 890-chunk kernel certificate classifies all finite boards
whose orbit is eventually confined to a diagonal strip of span twelve. -/
theorem span_twelve_standard {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N≤j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+12) :
    EventuallyStandard s :=
  classify_span_twelve (fun hf ha he hs => checkedRoster.eventual hf he ha hs) hf B N hs

/-- Trim the single vertical rim in span thirteen and apply the checked
width-twelve classification. Here span is the difference of the two
transverse levels, not the number of available levels. -/
theorem span_thirteen_standard {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N≤j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+13) :
    EventuallyStandard s :=
  classify_span_thirteen (fun hf ha he hs => checkedRoster.eventual hf he ha hs) hf B N hs

theorem oriented_span_thirteen_iff {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ OrientedSpan 13 s :=
  ⟨standard_oriented_span (by decide), SpanSound.oriented span_thirteen_standard hf⟩

theorem highway_iff_speed_and_span_thirteen :
    HighwayConjecture ↔
      (∀ s : State, FiniteSupport s.board → FinitePassage.PositiveUpperSpeed s) ∧
      (∀ s : State, FiniteSupport s.board → PeriodicTail s → OrientedSpan 13 s) :=
  highway_iff_upper_speed_and_span (by decide) span_thirteen_standard

#print axioms oriented_span_thirteen_iff
#print axioms highway_iff_speed_and_span_thirteen
#print axioms span_twelve_standard
#print axioms span_thirteen_standard

end LangtonsAnt.Twelve.Certified

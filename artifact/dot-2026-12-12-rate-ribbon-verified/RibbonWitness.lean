import RibbonVerified
import RibbonCompactVerified

namespace LangtonsAnt.FinitePassage.Span.Ribbon
example : Routes := routes_verified
example : Plans := plans_verified
example : Eight := verified
example {s : State} {a b c d : Int} (hs : InkRectangle s a b c d) :
    (∃ t, Probe.bare (Probe.bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := Certified.bare_iff hs
example {s : State} {a b c d : Int} {t : Nat} (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) (h : ∀ i<452, record s a b c d (t+i)=true ↔ beat i) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  (Certified.contiguous hs hw h).2
end LangtonsAnt.FinitePassage.Span.Ribbon

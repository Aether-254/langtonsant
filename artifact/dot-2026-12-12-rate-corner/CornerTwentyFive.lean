import CornerDescent

/-!
# Conditional exclusion of exact 25-tick runs of record departures
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

def Condensed (D : Atlas) : Prop := D.Full 12 ∧ D.Bounds 12 9 3

/-- No finite catalogue is asserted here. Supplying the two verified
obligations rules out 66 consecutive exact gaps (67 marks; the last is
at offset 1650, so 1651 observed departure bits suffice). -/
theorem Condensed.excludes {D : Atlas} (h : Condensed D)
    {v : View} {t : Nat} (hl : v.Legit) (p : v.Gaps t 25 66) : False :=
  (h.2.barrier h.1 (by decide) (by decide)).exclusion hl p

/-- Instantiate the lower bound of 25 separately, e.g. from an independent
23-tick certificate. This implication claims no example of period 27. -/
theorem Condensed.minimum27 {D : Atlas} (h : Condensed D)
    {s : State} {a b c d : Int} {t q : Nat}
    (hc : Span.SignalCycle s a b c d t q) (hs : Span.InkRectangle s a b c d)
    (hq : 25≤q) : 27≤q :=
  (h.2.barrier h.1 (by decide) (by decide)).minimum27 hc hs hq

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Condensed.excludes
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Condensed.minimum27

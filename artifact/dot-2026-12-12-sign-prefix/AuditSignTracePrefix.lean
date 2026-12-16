import SignTracePrefix

namespace LangtonsAnt.SignTrace.Pulse.Prefix

open BlackCountBound.Sluice.HueMarks (cost)

example : ¬Enough LangtonsAnt.blank 10000 23 :=
  fun h => (by decide : ¬24≤23) ((sharp Oblique.Clock.first_standard 23).mp h)

example : Reveals LangtonsAnt.blank 24 :=
  (reveals Oblique.Clock.first_standard 24).mpr (by decide)

example : decode (cost (run LangtonsAnt.blank 9977))=some 81 := blank 9977 (by decide)

example {s : State} {U : Nat} {v : Point} (hs : StandardHighwayFrom s U v) :
    Eql (cost (run s (U+18))) (cost (run s (U+33))) 23 ∧
    cost (run s (U+18)) 24=12 ∧ cost (run s (U+33)) 24=14 :=
  ⟨(alias hs).1,(endpoints hs).2.2⟩

#print axioms same_site
#print axioms change
#print axioms gap
#print axioms ledger
#print axioms measures
#print axioms range
#print axioms append
#print axioms exact_bits
#print axioms observe
#print axioms exact_counts
#print axioms truncated
#print axioms checked
#print axioms rotated
#print axioms turn_to
#print axioms same_tape
#print axioms origin
#print axioms reset
#print axioms physical
#print axioms cycle
#print axioms at_all
#print axioms inverse
#print axioms inject
#print axioms identify
#print axioms alias
#print axioms sharp
#print axioms physical_bits
#print axioms steps
#print axioms transport
#print axioms packed
#print axioms faithful
#print axioms unpack_iff
#print axioms valid
#print axioms reject
#print axioms low
#print axioms mask
#print axioms integrated
#print axioms restore
#print axioms endpoints
#print axioms language
#print axioms decoded
#print axioms forecast
#print axioms predicts
#print axioms reveals
#print axioms blank

end LangtonsAnt.SignTrace.Pulse.Prefix

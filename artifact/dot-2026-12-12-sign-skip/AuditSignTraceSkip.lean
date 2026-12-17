import SignTraceSkip

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral.Active Price

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hu : ∀ z, Cluster s z → ¬Supply z) : Covers s 104 :=
  supplied (Supply.of_finite hf) h (by omega) hu

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hb : Bridge104 s) : EventuallyStandard s ∨ Covers s 104 :=
  standard_or (Supply.of_finite hf) h hb

#print axioms skip_nil
#print axioms pay_cons
#print axioms pay_append
#print axioms Pack.widen
#print axioms Pack.relax
#print axioms Pack.prepend
#print axioms Pack.append
#print axioms Pack.tail
#print axioms Pack.capacity
#print axioms Pack.full
#print axioms Pack.count
#print axioms ready
#print axioms advance
#print axioms Ready.first
#print axioms Ready.cover
#print axioms start
#print axioms waiting
#print axioms avoid_cons
#print axioms charge
#print axioms squeeze
#print axioms heavy
#print axioms uniform
#print axioms all_short
#print axioms slot_length
#print axioms slot_iff
#print axioms Pack.indices
#print axioms Pack.sorted
#print axioms Pack.nodup
#print axioms Avoids.omitted
#print axioms Flood.certified
#print axioms optimal
#print axioms Covers.ticketed
#print axioms supplied
#print axioms divergent
#print axioms standard_or

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

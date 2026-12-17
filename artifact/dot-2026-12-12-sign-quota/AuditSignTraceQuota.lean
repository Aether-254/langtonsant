import SignTraceQuota

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral.Active

example {s : State} {P : Nat} (hp : 0<P) (a : Nat) :
    (∃ C, ∀ B, ∃ m, B≤m ∧ m*rate s P ≤ size s a (m*P)+C) ↔
      ∃ T, Equal s s T (T+P) :=
  (whole_iff hp).trans (metric_iff hp)

example {s : State} {P : Nat} (hs : Supply s) (hp : 0<P) (a : Nat) :
    (∃ C, ∀ B, ∃ m, B≤m ∧ m*rate s P ≤ size s a (m*P)+C) ↔
      ∃ T v, HighwayFrom s T P v :=
  whole_period hs hp

example {s : State} {P : Nat} (hs : Supply s) (hp : 0<P) (a : Nat) :
    (∃ B, ∀ n, B≤n → size s a (n+P)=size s a n+rate s P) ↔
      ∃ T v, HighwayFrom s T P v :=
  (increments_iff hp).trans (physical_iff hs hp)

#print axioms tick_on
#print axioms tick_off
#print axioms split
#print axioms cap
#print axioms mono
#print axioms compare
#print axioms flat
#print axioms many
#print axioms quiet
#print axioms balance
#print axioms nodup
#print axioms contains
#print axioms first_iff
#print axioms count
#print axioms ledger
#print axioms aligned
#print axioms rotate
#print axioms advance
#print axioms blocks
#print axioms shift
#print axioms offset
#print axioms from_core
#print axioms one
#print axioms base
#print axioms Base.previous
#print axioms Base.marked
#print axioms Base.allowance
#print axioms Base.cap
#print axioms Base.source
#print axioms Base.anchor
#print axioms First.inject
#print axioms New.forward
#print axioms New.geometry
#print axioms inside
#print axioms marking
#print axioms lower
#print axioms trimmed
#print axioms AtQuota.new
#print axioms metric_iff
#print axioms new_iff
#print axioms positive
#print axioms whole_iff
#print axioms AtQuota.increments
#print axioms at_least
#print axioms increments_iff
#print axioms physical_iff
#print axioms whole_period
#print axioms divergent

end LangtonsAnt.SignTrace.Grid.Local.Quota

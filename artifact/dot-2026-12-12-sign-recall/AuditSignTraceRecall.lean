import SignTraceRecall

namespace LangtonsAnt.SignTrace.Grid.Local.Recall

open Bilateral Bilateral.Active

example {s : State} {P : Nat} :
    Stable s P ↔ ∀ d, ∃ T, ∀ j, T≤j →
       Seen (Edge.arc s) j d → Seen (Edge.arc s) (j+P) d :=
  edge_local.trans shrinks.symm

example {s : State} {P : Nat} :
    Stable s P ↔ ∀ d, ∃ T, ∀ j, T≤j →
       Seen (Edge.node s) (j+P) d → Seen (Edge.node s) j d :=
  site_local.trans grows.symm

example {s : State} {P : Nat} (hs : Supply s) :
    (∃ T, ∀ j, T≤j → ∀ d, Seen (Edge.arc s) j d → Seen (Edge.arc s) (j+P) d) ↔
    ∃ U v, HighwayFrom s U P v :=
  edge_period hs

example {s : State} {P : Nat} (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    (¬∃ U v, HighwayFrom s U P v) ↔
    ∃ r, r<P ∧ Cold (Edge.node s) P r ∧ Cold (Edge.arc s) P r ∧
      Cold (Edge.arc s) P (back P r) ∧ (Joint s P r 0 ∨ Joint s P r 1) :=
  simultaneous hs h hp

#print axioms empty
#print axioms initial
#print axioms Seen.raise
#print axioms Seen.prev
#print axioms Prev.threshold
#print axioms at_gap
#print axioms Prev.transfer
#print axioms site
#print axioms edge
#print axioms adjacent
#print axioms shrinks
#print axioms grows
#print axioms Thresholds.through
#print axioms Kept.seen
#print axioms thresholds_iff
#print axioms edge_local
#print axioms Kept.all
#print axioms site_local
#print axioms Prev.unique
#print axioms discard
#print axioms Keeps.noOlder
#print axioms Exact.keeps
#print axioms NoOlder.phase
#print axioms NoOlder.exact
#print axioms no_older_iff
#print axioms keeps_iff
#print axioms Exact.bound
#print axioms Exact.capped
#print axioms Thresholds.exact
#print axioms Rise.lost
#print axioms rise_iff
#print axioms rising
#print axioms Rising.cold
#print axioms Rising.losses
#print axioms losses
#print axioms edge_geometry
#print axioms Exact.forward
#print axioms site_geometry
#print axioms edge_period
#print axioms site_period
#print axioms edge_cap
#print axioms site_cap
#print axioms site_escapes
#print axioms edge_escapes
#print axioms phase_back
#print axioms phase_next
#print axioms both
#print axioms incident
#print axioms fixed_offset
#print axioms simultaneous

end LangtonsAnt.SignTrace.Grid.Local.Recall

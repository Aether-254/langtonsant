import SignTraceEdge

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit Limit.Age

example {s : State} {P : Nat} :
    Stable s P ↔ ∀ d, ∃ T, ∀ i, T≤i → Again s i (i+d) → arc s (i+P)=arc s (i+d+P) :=
  by_gap

example {s : State} {P : Nat} (hs : Supply s) :
    (∃ T, ∀ i j, T≤i → Again s i j → arc s (i+P)=arc s (j+P)) ↔
      ∃ U v, HighwayFrom s U P v :=
  translation hs

example {s : State} {P : Nat} (hs : Supply s) (h : Stable s P)
    (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ ∀ T A H G B k, 0<k → ∃ n xs ys, B≤n ∧
      Net s T A H G n (2*((4*k-2+H)*D)+G+1) k xs ys :=
  supplied hs h hp hu

#print axioms ends
#print axioms flipped
#print axioms step_after
#print axioms incoming
#print axioms outgoing
#print axioms previous
#print axioms following
#print axioms exactly_one
#print axioms Closed.holds
#print axioms Holds.adjacent
#print axioms Holds.interior
#print axioms finite
#print axioms march
#print axioms stabilize
#print axioms Ordered_to_bounded
#print axioms Bounded.hit
#print axioms stable_iff
#print axioms by_gap
#print axioms of_forward
#print axioms All.forward
#print axioms geometry
#print axioms translation
#print axioms All.onset
#print axioms split
#print axioms escaping
#print axioms bit
#print axioms place
#print axioms trim_order
#print axioms trim_cross
#print axioms trim_each
#print axioms transport
#print axioms Net.distinct
#print axioms Net.starts
#print axioms Net.cross
#print axioms make
#print axioms supplied
#print axioms nonstandard

end LangtonsAnt.SignTrace.Grid.Local.Edge

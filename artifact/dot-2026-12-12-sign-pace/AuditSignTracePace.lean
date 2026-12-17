import SignTracePace

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace

open Bilateral.Active Price

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104) :
    ∃ W, Firm s W ∧ (Steady s W ↔ ∃ T v, HighwayFrom s T 104 v) ∧
      ∀ z, Cluster s z → Ceiling z W ∧ Burst z :=
  common (Supply.of_finite hf) h (by omega)

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hn : ¬∃ T v, HighwayFrom s T 104 v) (W B : Nat) :
    ∃ a t, B≤a ∧ B<t-a ∧ Cheap s W a a t ∧ bill s a a t=0 ∧ Split s 104 a t :=
  negative (Supply.of_finite hf) h (by omega) hn W B

#print axioms band
#print axioms ceiling
#print axioms Band.retained
#print axioms Band.bill
#print axioms Ceiling.bill
#print axioms firm
#print axioms Ceiling.burst
#print axioms dichotomy
#print axioms costly
#print axioms cheap
#print axioms escape
#print axioms steady_iff
#print axioms positive
#print axioms negative
#print axioms implies
#print axioms test
#print axioms common

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace

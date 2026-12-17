import SignTraceLabels

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral.Active Age

example {s : State} {P D : Nat} (hp : 0<P) (h : FrequentOld s P D) :
    ∃ l r', Possible s P l ∧ Possible s P r' ∧ Uniform s P l r' :=
  phase_grid hp (cofinal_grids h)

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hu : ∀ z, Cluster s z → ¬Supply z) :
    ∃ l r', Possible s 104 l ∧ Possible s 104 r' ∧ Uniform s 104 l r' :=
  labeled (Supply.of_finite hf) h (by omega) hu

#print axioms entry
#print axioms cart_size
#print axioms common
#print axioms lengths
#print axioms abundant
#print axioms thin
#print axioms Painted.reduce
#print axioms weaken_row
#print axioms Painted.shrink
#print axioms recur
#print axioms lasting
#print axioms Lasting.scales
#print axioms Lasting.fixed
#print axioms width_bound
#print axioms tag_in
#print axioms roster_size
#print axioms possible
#print axioms admissible
#print axioms marked
#print axioms undo
#print axioms behind
#print axioms arrive
#print axioms leave
#print axioms neighbor
#print axioms twins
#print axioms uniform
#print axioms phase_grid
#print axioms labeled
#print axioms nonstandard

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

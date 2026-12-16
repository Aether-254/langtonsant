import SignTraceRemote

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing

open Bilateral.Active Bilateral.Active.Focus Bilateral.Debit

example (s : State) : Frequent s ↔ Supply s ∧ Moves s := arbitrary
example (s : State) : Temporal s ↔ Supply s ∧ Moves s := temporal_iff
example (s : State) : Thick s ↔ ¬(Supply s ∧ Moves s) := complete

example {s : State} {n R : Nat} (h : Single (run s n) R) :
    Supply s ∧ ∀ xs, Stock s xs → xs.length≤n+(2*R+1)^2+1 :=
  ⟨h.backward,fun _ hh => h.price hh⟩

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104) :
    (¬∃ U v, HighwayFrom s U 104 v) ↔ ∀ T R L, Labelled s 104 T R L :=
  phased (Supply.of_finite hf) h (by decide)

#print axioms Single.supply
#print axioms Frequent.supply
#print axioms Remote.persist
#print axioms missing
#print axioms arbitrary
#print axioms complete
#print axioms single_iff
#print axioms Single.initial
#print axioms Single.backward
#print axioms Single.price
#print axioms Remote.delayed
#print axioms OneLater.single
#print axioms Temporal.frequent
#print axioms all_soon
#print axioms temporal_iff
#print axioms either_test
#print axioms delay_pair
#print axioms downgrade
#print axioms labelled
#print axioms labelled_thick
#print axioms periodic
#print axioms phased
#print axioms roles
#print axioms terminals
#print axioms initials
#print axioms mixed

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing

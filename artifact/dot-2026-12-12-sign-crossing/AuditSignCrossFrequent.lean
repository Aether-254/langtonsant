import SignCrossFrequent

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing

open Bilateral.Active Bilateral.Active.Focus

example {s : State} (hs : Supply s) (hm : ¬Moves s) (R L : Nat) :
    ∃ V, ∀ i j, V≤i → Record s i j → ∃ k l n, Block s i j k l n R L :=
  late hs hm R L

example {s : State} (hf : FiniteSupport s.board) : Moves s ↔ Frequent s :=
  test (Supply.of_finite hf)

example {s : State} (hf : FiniteSupport s.board) :
    ¬Moves s ↔ ∀ T R L, ∃ n x y, T≤n ∧ x≠y ∧ ∀ a, a≤L →
      Remote (run s (n+a)) R x ∧ Remote (run s (n+a)) R y :=
  obstruction (Supply.of_finite hf)

#print axioms Adjacent.unique
#print axioms increase
#print axioms Adjacent.ends
#print axioms adjacent
#print axioms successor
#print axioms overlap
#print axioms separate
#print axioms escape_two
#print axioms reserve
#print axioms outside_two
#print axioms Block.sites
#print axioms Block.pair
#print axioms Block.margins
#print axioms fit
#print axioms late
#print axioms cofinal
#print axioms Block.remote_pair
#print axioms thick
#print axioms incompatible
#print axioms frequent
#print axioms test
#print axioms obstruction

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing

import EndBook

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints

example (M : Nat) :
    (∃ t, FiniteSupport t.board ∧ InkAtMost (run t 55) M ∧
      Mouth.Pocket.Ten.rangeSize t 55≤18) ↔ 7≤M := by
  rw [terminal (Nat.le_refl 18)]
  have ht := ink_threshold (Nat.le_refl 18) M
  have hb := bounded (Nat.le_refl 18) M
  change (chart 18 M=55 ↔ 7≤M) at ht
  change chart 18 M≤55 at hb
  omega

example (s : State) (h : Mouth.Pocket.Ten.rangeSize s 55≤18) :
    (run s 55).dir≠s.dir :=
  (maximal_eighteen h).1

#print axioms board
#print axioms unwind
#print axioms point
#print axioms reverse_cover
#print axioms cover_iff
#print axioms covered
#print axioms same_range
#print axioms same_tally
#print axioms panel_sparse
#print axioms start
#print axioms finish
#print axioms ink_board
#print axioms terminal_upper
#print axioms terminal_exact
#print axioms both
#print axioms head
#print axioms absent
#print axioms one
#print axioms growth_step
#print axioms growth
#print axioms parity
#print axioms partition
#print axioms imbalance
#print axioms gain_clock
#print axioms balanced
#print axioms three
#print axioms compass_step
#print axioms compass
#print axioms code_inj
#print axioms same
#print axioms nonzero
#print axioms terminal
#print axioms turn_price
#print axioms maximal
#print axioms odd_turn
#print axioms maximal_eighteen
#print axioms nonzero_sixteen

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints

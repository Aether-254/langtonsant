import SignTracePrice

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

example (s : State) {T b t : Nat} (hb : T≤b) (ht : b≤t) :
    ∃ a xs u, T≤a ∧ a≤b ∧ Trace s a t xs ∧ Valid s T b t u ∧ xs.length=u t ∧
      (∀ p ys, T≤p → p≤b → Trace s p t ys → xs.length≤ys.length) ∧
      (∀ v, Valid s T b t v → ∀ i, T≤i → i≤t → v i≤u i) :=
  duality s hb ht

example (s : State) (i : Nat) : bill s i i i=0 :=
  zero s (Nat.le_refl _) (Nat.le_refl _)

example (s : State) (P : Nat) : Stable s P ↔ ∀ n, ∃ T, Books s P n T := stable

#print axioms tail
#print axioms Valid.retained
#print axioms Valid.lower
#print axioms Valid.local
#print axioms waits
#print axioms local_iff
#print axioms Ticket.kept_step
#print axioms Ticket.cost_step
#print axioms best_new
#print axioms best_old
#print axioms picked
#print axioms cheapest
#print axioms update
#print axioms posted
#print axioms chosen
#print axioms boundary
#print axioms advance
#print axioms Reaches.later
#print axioms save
#print axioms proposed
#print axioms sound
#print axioms route
#print axioms blank
#print axioms unchanged
#print axioms previous
#print axioms untouched
#print axioms revisited
#print axioms first
#print axioms best_cost
#print axioms next_bill
#print axioms new_bill
#print axioms valid
#print axioms least
#print axioms greatest
#print axioms attained
#print axioms zero
#print axioms duality
#print axioms close_iff
#print axioms lower_iff
#print axioms wider
#print axioms trivial_bound
#print axioms empty_iff
#print axioms Ticket.shift_kept
#print axioms Ticket.shift_cost
#print axioms Ticket.shift_step
#print axioms Ticket.shift_best
#print axioms Ticket.shift_zero
#print axioms Pattern.next
#print axioms Pattern.ticket_eq
#print axioms Pattern.bill_eq
#print axioms causal
#print axioms reset
#print axioms ordered_pattern
#print axioms ordered_books
#print axioms Books.zeros
#print axioms Zeros.ordered
#print axioms horizon
#print axioms stable
#print axioms fixed_zero
#print axioms light_iff
#print axioms slow_iff
#print axioms burst_price
#print axioms burst_dual
#print axioms low

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price

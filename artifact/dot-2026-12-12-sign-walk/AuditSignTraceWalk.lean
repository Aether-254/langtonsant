import SignTraceWalk

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Price

example (s : State) {T b t : Nat} (ha : T≤b) (ht : b≤t) :
    ∃ ys, Maximum s T b t ys ∧ Price.bill s T b t+pay b ys=t-b :=
  equal_value s ha ht

example {s : State} {T b t : Nat} {ys : List (Nat × Nat)}
    (h : Maximum s T b t ys) (ha : T≤b) (ht : b≤t) :
    ∃ p xs, T≤p ∧ p≤b ∧ Trace s p t xs ∧ xs.length=Price.bill s T b t ∧
      xs.length+pay b ys=t-b ∧ ∀ k, k∈xs ↔ b≤k ∧ k<t ∧ k∉slots b ys :=
  exact_from_schedule h ha ht

example {s : State} {P : Nat} (h : Stable s P) (hp : 0<P) :
    Tagged s P ↔ Slow s := tagged_iff h hp

#print axioms head
#print axioms Pack.walk
#print axioms Pack.realize
#print axioms Pack.price
#print axioms no_line
#print axioms vacant
#print axioms Schedule.pack
#print axioms Pack.plain
#print axioms Schedule.realize
#print axioms Schedule.price
#print axioms whole_wait
#print axioms keep_cons
#print axioms keep_le
#print axioms slots_append
#print axioms split_mem
#print axioms divide
#print axioms decompose
#print axioms Schedule.cross
#print axioms exact_from_route
#print axioms equal_value
#print axioms maximum_iff
#print axioms exact_from_schedule
#print axioms horizon_zero
#print axioms dense_iff
#print axioms Covers.tagged
#print axioms Tagged.dense
#print axioms tagged_iff
#print axioms covers_iff
#print axioms dense_burst
#print axioms excluded
#print axioms charged_iff

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

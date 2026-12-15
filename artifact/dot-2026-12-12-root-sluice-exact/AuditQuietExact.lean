import QuietExact

namespace LangtonsAnt.BlackCountBound.Sluice.Exact

example (W d : Nat) (hW : 0<W) (hd : 0<d) : Prices W d ↔ Q W+1≤d :=
  optimal hW hd

example (W C d : Nat) (hW : 0<W) (hd : 0<d) (hc : W≤C) :
    FiniteTest W d C ↔ Q W+1≤d := finite_optimal hW hd hc

example (W n C : Nat) (hW : 0<W) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧ Lexicon.mark f.toState W W n=0) ↔
      n≤restricted W C := by_count hW

example (s : State) (W a n : Nat) (hW : 0<W) (ha : W≤a) :
    ((n/(Q W+1) : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  event_bound s hW ha n

example (W : Nat) (hW : 0<W) : Q W<TwoWay.cost W :=
  limit hW

example (W d : Nat) (hW : 0<W) :
    Q W<d ↔ ∀ x∈Pigment.Prism.tree W, duration d x<d :=
  cutoff hW

#print axioms stored_of_covered
#print axioms model_key
#print axioms model_initial
#print axioms Stored.no_miss
#print axioms Stored.next
#print axioms Stored.run
#print axioms Stored.quiet
#print axioms shifted
#print axioms miss
#print axioms correct
#print axioms append
#print axioms advance
#print axioms accepted
#print axioms decompose
#print axioms fuel
#print axioms simulated
#print axioms realized
#print axioms exact
#print axioms canonical
#print axioms next_key
#print axioms cap
#print axioms paid
#print axioms upper
#print axioms reachable
#print axioms stable
#print axioms budget
#print axioms ends
#print axioms at_key
#print axioms lower
#print axioms attained
#print axioms mono
#print axioms subset
#print axioms nonempty
#print axioms maximum
#print axioms limit
#print axioms bounded
#print axioms complete
#print axioms witness
#print axioms test
#print axioms congruent
#print axioms restricted_bound
#print axioms pool
#print axioms restricted_witness
#print axioms by_count
#print axioms restricted_mono
#print axioms restricted_upper
#print axioms saturated
#print axioms deadline
#print axioms listed
#print axioms envelope
#print axioms event_bound
#print axioms paid_price
#print axioms sufficient
#print axioms necessary
#print axioms finite_optimal
#print axioms optimal
#print axioms first
#print axioms second
#print axioms cutoff
#print axioms certificate
#print axioms long
#print axioms snapshots
#print axioms signed
#print axioms accounted
#print axioms finite
#print axioms finite_prefix

end LangtonsAnt.BlackCountBound.Sluice.Exact

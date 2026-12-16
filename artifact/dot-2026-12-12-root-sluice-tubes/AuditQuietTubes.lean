import QuietTubes

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes

example {s : State} {b : Bool} {X : Int} {n : Nat}
    (hf : Loans.Fresh s b X) (hc : Loans.Cross s b X n) :
    ∃ t p q, Tube s b X n (Loans.depth s b X n) t p q :=
  tube hf hc

example {s : State} {b : Bool} {L : List Int} {n K : Nat}
    (hd : L.Nodup)
    (h : ∀ X∈L, Loans.Fresh s b X ∧ Loans.Cross s b X n ∧ Loans.depth s b X n≤K) :
    weight s b n L≤area (slab s b L) (n-(2*K+4)) (n+2*K+6) :=
  window hd h

example {s : State} {b up : Bool} {n K : Nat} (hc : Clear s b up n K) :
    4*K*(K+3)≤mass s b up n K :=
  quadratic hc

example (f : FiniteState) {b up : Bool} {n K : Nat} (hc : Clear f.toState b up n K) :
    4*K*(K+3)≤area (fun m => (f.run m).black.length) (n-(2*K+4)) (n+2*K+6) :=
  population f hc

example (f : FiniteState) {b up : Bool} (hu : Loans.High f.toState b up) (A K : Nat) :
    ∃ a≥A, 4*K*(K+3)≤area (fun m => (f.run m).black.length) a (a+4*K+10) :=
  finite_window f hu A K

#print axioms odd
#print axioms half
#print axioms mode
#print axioms positive
#print axioms clock
#print axioms first
#print axioms slice
#print axioms through
#print axioms assemble
#print axioms tube
#print axioms nodup
#print axioms member
#print axioms one
#print axioms two
#print axioms append
#print axioms subwindow
#print axioms add
#print axioms compare
#print axioms lower
#print axioms first_four
#print axioms core
#print axioms last_four
#print axioms toll
#print axioms persistent
#print axioms time
#print axioms disjoint
#print axioms split
#print axioms ledger
#print axioms window
#print axioms contained
#print axioms support
#print axioms finite
#print axioms mem_trail
#print axioms distinct
#print axioms depth_back
#print axioms signed_back
#print axioms eligible
#print axioms series
#print axioms quadratic
#print axioms population
#print axioms cutoff
#print axioms ray
#print axioms cofinal
#print axioms late_window
#print axioms finite_window

end LangtonsAnt.BlackCountBound.Sluice.Tubes

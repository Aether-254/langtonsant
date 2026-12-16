import SignTraceFactors

namespace LangtonsAnt.SignTrace

example {R Q : Board} {X : List Point} {c : Bool} (h : Apart R Q X c)
    (s : State) (a n : Nat) :
    Link R Q c (pool (oriented (axisParity s)) X n) s a n (2*n*X.length+1) :=
  same_orbit h s a n

example {R Q : Board} {X : List Point} {c : Bool} (h : Apart R Q X c)
    (F : Family) (n : Nat) :
    Ratio F R Q n (4*n*X.length+1) :=
  general h F n

example {R Q : Board} {X : List Point} {c : Bool} (h : Apart R Q X c)
    (F : Family) : ZeroEntropy F R ↔ ZeroEntropy F Q :=
  zero_entropy h F

#print axioms length
#print axioms letter
#print axioms later
#print axioms first
#print axioms rolling
#print axioms shift
#print axioms translated
#print axioms back
#print axioms exact
#print axioms ambiguity
#print axioms all_directions
#print axioms aligned
#print axioms available
#print axioms unrestricted
#print axioms common_axis
#print axioms cell_size
#print axioms pool_size
#print axioms four
#print axioms two
#print axioms recover
#print axioms submit
#print axioms any_window
#print axioms fixed_axis
#print axioms same_orbit
#print axioms absent
#print axioms orbit_axis
#print axioms generated
#print axioms prepend
#print axioms unique
#print axioms realized
#print axioms present
#print axioms minimum
#print axioms size_catalog
#print axioms estimate
#print axioms compare
#print axioms general
#print axioms oriented_ratio
#print axioms single
#print axioms clear
#print axioms supported
#print axioms quadratic
#print axioms linear
#print axioms margin
#print axioms symmetric
#print axioms transport
#print axioms zero_entropy

end LangtonsAnt.SignTrace

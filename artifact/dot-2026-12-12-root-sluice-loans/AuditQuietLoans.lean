import QuietLoans

namespace LangtonsAnt.BlackCountBound.Sluice.Loans

example (s : State) (b : Bool) (X : Int) (n : Nat)
    (h : Scars.Pale s) (hf : Fresh s b X) (hc : Cross s b X n) :
    ∃ i k j l, Returns s b X n i k j l :=
  returns h hf hc

example (s : State) (b : Bool) (X : Int) (n i k j l : Nat)
    (h : Returns s b X n i k j l) :
    8*depth s b X n+8≤(j-i)+(l-k) :=
  (total h).2.2

example (s : State) (b : Bool) (X : Int) (n i k j l W : Nat)
    (h : Returns s b X n i k j l) (hw : W<4*depth s b X n) :
    cacheMissBit s W j=true ∧ cacheMissBit s W l=true :=
  both h hw

example (s : State) (b up : Bool)
    (hs : FiniteSupport s.board) (h : Scars.Pale s) (hu : High s b up) :
    ∃ R : Int, ∀ X, R<sign up X → Repeats s b X :=
  repeated_ray hs h hu

example (s : State) (b up : Bool) (A : Nat)
    (hs : FiniteSupport s.board) (h : Away s b up) :
    ∃ R : Int, ∀ X, R<sign up X →
      ∃ i k, Pair s b X i k ∧ A<i ∧ A<k ∧ Scars.Scar s i ∧ Scars.Scar s k :=
  permanent_ray hs h A

example (s : State) (b up : Bool)
    (hs : FiniteSupport s.board) (h : Away s b up) : Scars.Growth s :=
  black hs h

#print axioms origin
#print axioms pending
#print axioms no_visit
#print axioms clears
#print axioms return_of
#print axioms duration
#print axioms miss
#print axioms evict
#print axioms along
#print axioms equal_phase
#print axioms pair
#print axioms remote
#print axioms matching
#print axioms returns
#print axioms lasting
#print axioms frozen
#print axioms one
#print axioms two
#print axioms leg
#print axioms span
#print axioms separated
#print axioms total
#print axioms long_one
#print axioms both
#print axioms either_miss
#print axioms expires
#print axioms initial
#print axioms late
#print axioms crossed
#print axioms deep
#print axioms excursion
#print axioms recurring
#print axioms weaken
#print axioms residue
#print axioms fixed_misses
#print axioms clean
#print axioms repeated_ray
#print axioms permanent_ray
#print axioms frequent
#print axioms black
#print axioms not_away

end LangtonsAnt.BlackCountBound.Sluice.Loans

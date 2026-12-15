import QuietWidth

namespace LangtonsAnt.BlackCountBound.Sluice.Width

example (W : Nat) : Exact.Q W=Exact.Q (Lag.round W)+W%4 := law W

example : Exact.Q 3=3 := small (by decide)

example : Exact.Q 19=Exact.Q 16+3 :=
  aligned (V:=16) (r:=3) (by decide) (by decide)

example (W h d : Nat) (hw : 0<W) (hh : h≤W%4) (hd : 0<d) :
    Tilt W h d ↔ Exact.Q W+1-h≤d :=
  optimal hw hh hd

example (W d : Nat) (hw : 0<W) (hd : 0<d) :
    Paired W d ↔ Exact.Q (Lag.round W)+1≤d :=
  paired_optimal hw hd

example (s : State) (W a n : Nat) (hW : 0<W) (ha : Lag.round W≤a) :
    (((n-W%4)/Exact.price (Lag.round W) : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n :=
  same_window s hW ha n

#print axioms rewind_run
#print axioms prior
#print axioms finite_rewind
#print axioms future
#print axioms stored
#print axioms protected_prefix
#print axioms later
#print axioms widen
#print axioms widen_finite
#print axioms origin
#print axioms lower
#print axioms linear
#print axioms monotone
#print axioms surplus
#print axioms covered
#print axioms restricted_lower
#print axioms clip
#print axioms shrink
#print axioms upper
#print axioms law
#print axioms aligned
#print axioms small
#print axioms price
#print axioms restricted_upper
#print axioms pair_bound
#print axioms weaken
#print axioms necessary
#print axioms shifted_optimal
#print axioms paired_optimal
#print axioms same_window
#print axioms slide
#print axioms unshifted
#print axioms gain
#print axioms sufficient
#print axioms necessary_offset
#print axioms optimal
#print axioms frontier
#print axioms all_shallow

end LangtonsAnt.BlackCountBound.Sluice.Width

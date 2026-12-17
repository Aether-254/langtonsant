import SignTraceReader

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Profiles Bilateral.Active

example (s : State) (a n : Nat) :
    build (clip (shiftedFilm (reel s) a) (max n (need n)) n) n 0 = size s a n :=
  localSize_eq s a n

example {F G : Film} {L n m i : Nat} (hc : need n≤L) (hm : m≤n) (hi : i+m≤L)
    (h : ∀ a k, 0<k → 4*k+1≤n → a+(4*k+2)≤L → F a k=G a k) :
    build F m i=build G m i := locality hc h hm i hi

example {s : State} (hf : FiniteSupport s.board) (hb : Bridge104 s) :
    EventuallyStandard s ↔ Matches (reel s) 104 ∧ KeepsUp (reel s) 0 :=
  standard (Supply.of_finite hf) hb 0

#print axioms every_iff
#print axioms forbidden_iff
#print axioms negated
#print axioms test_iff
#print axioms transfer
#print axioms test_eq
#print axioms relay_trial
#print axioms Relays.same
#print axioms seed_iff
#print axioms row_iff
#print axioms trial_eq
#print axioms row_eq
#print axioms equation
#print axioms parity_change
#print axioms changes
#print axioms launched
#print axioms bump_correct
#print axioms same
#print axioms nextRow_correct
#print axioms built
#print axioms answer
#print axioms launch_eq
#print axioms next_eq
#print axioms locality
#print axioms known
#print axioms clipped
#print axioms shifted_points
#print axioms shifted_size
#print axioms reel_shift
#print axioms localSize_eq
#print axioms keeps_up
#print axioms standard

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

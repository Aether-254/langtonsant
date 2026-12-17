import SignTraceRoute

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route

open Age Bilateral.Active

example {s : State} {P D : Nat} (h : FrequentOld s P D) (T K : Nat) :
    ∃ L, ∀ t, T+L≤t → ∃ xs, Trace s T t xs ∧ K*xs.length≤t-T :=
  (slow h).from T K

example {s : State} (hf : FiniteSupport s.board) (hb : Bridge104 s) :
    EventuallyStandard s ↔ Stable s 104 ∧ Burst s :=
  standard_iff (Supply.of_finite hf) hb

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hu : ∀ z, Cluster s z → ¬Supply z) (o : Point) (K : Nat) :
    ∃ L, ∀ t, L≤t → K*high s o t≤t :=
  (free (Supply.of_finite hf) h (by omega) hu).calm o K

#print axioms Stitched.append
#print axioms Trace.append
#print axioms jump
#print axioms single
#print axioms size
#print axioms stamps
#print axioms straight
#print axioms Trace.splice
#print axioms Trace.splice_exact
#print axioms Trace.skipped
#print axioms between
#print axioms back
#print axioms rest
#print axioms pack
#print axioms bounded
#print axioms affine
#print axioms late
#print axioms Light.weaken
#print axioms Light.prepend
#print axioms uniform
#print axioms slow
#print axioms Stitched.control
#print axioms Trace.control
#print axioms Trace.near
#print axioms Slow.from
#print axioms Slow.fan
#print axioms Slow.rise
#print axioms attained
#print axioms current
#print axioms Trace.distance
#print axioms Slow.calm
#print axioms Escapes.peaks
#print axioms Peaks.escapes
#print axioms Peaks.not_slow
#print axioms projection
#print axioms translates
#print axioms motion
#print axioms burst_iff
#print axioms free
#print axioms Burst.supplied
#print axioms Burst.translated
#print axioms actual
#print axioms standard_motion
#print axioms standard_iff
#print axioms peaks_iff

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route

import SignTraceYield

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

open Bilateral.Active Limit Limit.Age

example {s : State} {P : Nat} (h : Stable s P) (hp : 0<P) :
    ∃ W, Law s P W ∧
    (∀ z, Cluster s z → ∃ r, r<P ∧ ∀ a n, size z a n = pattern s P (r+a) n) ∧
    (∀ n, ∃ B, ∀ a, B≤a → size s a n = pattern s P a n) :=
  shape h hp

example {s : State} {P : Nat} (hs : Supply s) (h : Stable s P)
    (hp : 0<P) (hu : Unlimited s) :
    ∃ D, 0<D ∧ ∀ a, ∃ C,
      (∀ z, Cluster s z → ∀ b n, D*size s a n+n ≤ D*size z b n+C) ∧
      (∀ n, ∃ B, ∀ b, B≤b → D*size s a n+n ≤ D*size s b n+C) := by
  obtain ⟨D,hd,hh⟩ := deficit hs h hp hu
  refine ⟨D,hd,?_⟩
  intro a
  obtain ⟨C,hc⟩ := hh a
  exact ⟨C,hc.limits,hc.far⟩

example {s : State} (hf : FiniteSupport s.board) (hb : Bridge104 s) :
    EventuallyStandard s ↔ Stable s 104 ∧
      ∀ d, 0<d → ∀ B, ∃ n, B≤n ∧ ∀ T, ∃ b, T≤b ∧ d*size s b n ≤ d*size s 0 n+n :=
  standard_follows (Supply.of_finite hf) hb 0

#print axioms fit
#print axioms finite_windows
#print axioms limit_windows
#print axioms shifted
#print axioms Fit.lower
#print axioms Fit.upper
#print axioms match_flag
#print axioms pattern_iff
#print axioms pattern_shift
#print axioms window_pattern
#print axioms limit_pattern
#print axioms Fit.add
#print axioms Fit.period
#print axioms law
#print axioms Law.bounded
#print axioms phase_fee
#print axioms Law.period
#print axioms Law.whole
#print axioms shape
#print axioms limit_floor
#print axioms late_floor
#print axioms event
#print axioms Thick.many
#print axioms Thick.charge
#print axioms Thick.priced
#print axioms paid
#print axioms cost
#print axioms old
#print axioms lost
#print axioms Loss.lower
#print axioms Loss.deficit
#print axioms deficit
#print axioms gap
#print axioms Deficit.no_tracks
#print axioms Deficit.no_follows
#print axioms Loss.no_slope
#print axioms close
#print axioms bounded
#print axioms follows
#print axioms tracks
#print axioms at_slope
#print axioms finite_limit
#print axioms standard_outputs
#print axioms standard_follows
#print axioms standard_slope
#print axioms standard_tracks
#print axioms nonstandard

end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles

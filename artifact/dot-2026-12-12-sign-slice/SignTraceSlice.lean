import SignSliceFilm

/-!
# Observation-only forms of the period and deficit criteria

A common cutoff and one cutoff per k are distinct hypotheses. The
104 result with separate cutoffs keeps the classified finite-limit
bridge explicit and uses the additional source growth comparison.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def event (F : Film) (a n : Nat) : Bool :=
  decide (decode F a (n+1)+decode F (a+1) (n+1) =
    decode F a (n+2)+decode F (a+1) n+1)

theorem event_iff :
    event (film s) a n=true ↔ Next s a (a+(n+1)) := by
  unfold event
  simp only [reconstruct,decide_eq_true_eq]
  rw [mixed]
  by_cases he : Next s a (a+(n+1))
  · rw [tick_on he]
    exact iff_of_true rfl he
  rw [tick_off he]
  exact iff_of_false (by omega) he

theorem box :
    (∀ a k, 0<k → a+(4*k+1)≤L → 4*k+1≤n →
      film s (T+a) k=film z (U+a) k) ↔ Pairs s z T U L n := by
  rw [←finite]
  unfold Bits film
  simp only [odd_iff]

theorem one_cutoff (hs : Supply s) :
    (∃ T, ∀ i, T≤i → ∀ k, 0<k → film s i k=film s (i+P) k) ↔
      ∃ U v, HighwayFrom s U P v := by
  rw [←physical_iff hs]
  unfold Uniform Check film
  simp only [odd_iff]

theorem some_limit (hs : Supply s) (hp : 0<P) (h : Matches (film s) P)
    (hg : Catches (film s) a) :
    ∃ z, Limit.Cluster s z ∧ Supply z :=
  finite_limit hs (matches_iff.mp h) hp (.inl (catches.mp hg))

theorem standard (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Matches (film s) 104 ∧ Catches (film s) a := by
  rw [matches_iff,catches]
  exact standard_follows hs hb a

theorem standard_sizes (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Sizes s 104 ∧ Follows s a := by
  rw [←sizes]
  exact standard_follows hs hb a

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

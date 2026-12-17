import SignTraceSlice

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral.Active Profiles

example {s z : State} {T U L n : Nat} :
    (∀ a k, 0<k → a+(4*k+1)≤L → 4*k+1≤n →
      film s (T+a) k=film z (U+a) k) ↔
    (∀ a d, a+d<L → d<n →
      ((run s (T+a+d)).pos=(run s (T+a)).pos ↔
       (run z (U+a+d)).pos=(run z (U+a)).pos)) := box

example {s : State} {P : Nat} (hs : Supply s) :
    (∃ T, ∀ i, T≤i → ∀ k, 0<k → film s i k=film s (i+P) k) ↔
      ∃ U v, HighwayFrom s U P v := one_cutoff hs

example {s : State} (hf : FiniteSupport s.board) (hb : Bridge104 s) :
    EventuallyStandard s ↔
      (∀ k, 0<k → ∃ B, ∀ i, B≤i → film s i k=film s (i+104) k) ∧
      (∀ d, 0<d → ∀ B, ∃ n, B≤n ∧ ∀ T, ∃ b, T≤b ∧
        d*decode (film s) b n ≤ d*decode (film s) 0 n+n) :=
  standard (Supply.of_finite hf) hb 0

#print axioms empty
#print axioms step
#print axioms singleton
#print axioms step_options
#print axioms first_cut
#print axioms next_cut
#print axioms branch
#print axioms mixed
#print axioms zero_turn
#print axioms Rows.bits
#print axioms recover_last
#print axioms Bits.rows
#print axioms parity
#print axioms tick_eq
#print axioms Rows.turns
#print axioms cut
#print axioms Turns.carry
#print axioms Turns.pairs
#print axioms Pairs.first
#print axioms Pairs.rows
#print axioms finite
#print axioms finite_next
#print axioms entire
#print axioms band
#print axioms full
#print axioms uniform
#print axioms scan
#print axioms sizes
#print axioms physical_iff
#print axioms odd_iff
#print axioms add_bit
#print axioms reconstruct
#print axioms matches_iff
#print axioms catches
#print axioms event_iff
#print axioms box
#print axioms one_cutoff
#print axioms some_limit
#print axioms standard
#print axioms standard_sizes

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

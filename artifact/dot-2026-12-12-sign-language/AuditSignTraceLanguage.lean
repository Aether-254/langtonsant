import SignTraceLanguage

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Language

open Bilateral.Active.Focus Pigment BlackCountBound.Lexicon

example (M : Nat) :
    (futures (Prism.tree M)).Nodup ∧ (futures (Prism.tree M)).length=count M ∧
    ∀ x, x∈futures (Prism.tree M) ↔ ∃ s, Soon s M ∧ readColor s=x := total M

example (N M : Nat) (h : N≤M) :
    (futures (stratum N M)).Nodup ∧
    (futures (stratum N M)).length=count M-count N ∧
    ∀ x, x∈futures (stratum N M) ↔ ∃ s, Slice s N M ∧ readColor s=x := full h

example {s : State} (hm : ¬Moves s) {l : List Nat} (hl : l.Nodup)
    (hh : ∀ i∈l, Slice (run s i) 5 8) : l.length≤count 8-count 5 :=
  slice_charge (by decide) hl (before hm l) hh

example {s : State} {N : Nat} (hs : Soon s N) :
    Soon s 0 ↔ ready 0 (Ledger.tape s N)=true :=
  (promised hs).symm

#print axioms listed
#print axioms covered
#print axioms build
#print axioms soon
#print axioms language
#print axioms reads
#print axioms predicted
#print axioms posed
#print axioms Match.symm
#print axioms Match.normal
#print axioms Match.path
#print axioms active_transfer
#print axioms Match.active
#print axioms Match.transfer
#print axioms Match.same
#print axioms predict_iff
#print axioms shared
#print axioms shorten
#print axioms extend
#print axioms injective
#print axioms early_nodup
#print axioms early_size
#print axioms early_iff
#print axioms early_subset
#print axioms early_test
#print axioms stratum_mem
#print axioms stratum_nodup
#print axioms stratum_iff
#print axioms canonical
#print axioms split
#print axioms balance
#print axioms size
#print axioms zero
#print axioms separate
#print axioms total
#print axioms full
#print axioms normalized
#print axioms before
#print axioms unique
#print axioms charge
#print axioms slice_charge
#print axioms often
#print axioms match_shift
#print axioms Slice.shift
#print axioms Slice.often
#print axioms slice_often
#print axioms shift_count
#print axioms time_cost
#print axioms reach_cost
#print axioms latest
#print axioms latest_cost
#print axioms ready_iff
#print axioms test
#print axioms promised
#print axioms unvisited
#print axioms fresh_black
#print axioms last_bit
#print axioms last_count
#print axioms first_use_cost
#print axioms geometric_cost

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Language

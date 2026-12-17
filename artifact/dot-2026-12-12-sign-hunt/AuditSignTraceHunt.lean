import SignTraceHunt

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

open Bilateral.Active Bilateral.Active.Compact

example {s : State} (hn : ∀ z, Cluster s z → ¬Supply z) (R L : Nat) :
    ∃ N B, ∀ t, B≤t → ∀ q : Point, ∃ p, p≠q ∧ Refuge s t N R L p :=
  exception hn R L

example {s : State} {S : Nat → Prop} {k : Nat}
    (h : ∀ N B, ∃ t, B≤t ∧ S t ∧ ¬Seen (k+1) (run s t) N) :
    ∃ z, Along s S z ∧ Cap z k := small_limit.mpr h

#print axioms escape
#print axioms uniform
#print axioms first_bits
#print axioms same
#print axioms found_probe
#print axioms Black.at_cut
#print axioms Black.site
#print axioms Black.distinct
#print axioms Found.seen
#print axioms earliest
#print axioms roster
#print axioms Seen.found
#print axioms Seen.le_cap
#print axioms seen_probe
#print axioms extend
#print axioms overflow
#print axioms threshold
#print axioms small_limit
#print axioms unlimited
#print axioms prune
#print axioms Seen.outside
#print axioms outside
#print axioms refuge
#print axioms blocks
#print axioms criterion
#print axioms entries
#print axioms every
#print axioms urgent
#print axioms exception

end LangtonsAnt.SignTrace.Grid.Local.Limit.Hunt

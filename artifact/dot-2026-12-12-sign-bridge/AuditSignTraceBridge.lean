import SignTraceBridge

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge

open Bilateral.Active Bilateral.Active.Focus

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hn : ¬∃ U v, HighwayFrom s U 104 v) (T R : Nat) :
    ∃ B, ∀ n, B≤n → ∃ i j, Link s 104 T R n i j :=
  finite hf h (by decide) hn T R

example {s : State} (hs : Supply s) (T : Nat) :
    ¬Moves s ↔ ∀ R, ∃ B, ∀ n, B≤n → Wide s T R R n := symmetric hs T

example {s : State} {T N : Nat} (hm : ¬Moves s) (hd : Soon (run s T) N)
    {l : List Nat} (hl : l.Nodup) (hh : ∀ n∈l, T+N+5≤n ∧ ¬Wide s T 5 6 n) :
    l.length≤4096 := temporal_cost hm hd hl hh

#print axioms supply
#print axioms hold
#print axioms prior
#print axioms eventually_prior
#print axioms earlier
#print axioms later
#print axioms join
#print axioms Span.used
#print axioms Span.unique
#print axioms exactly
#print axioms inner
#print axioms span_iff
#print axioms Span.white
#print axioms Span.through
#print axioms Span.black
#print axioms Span.beyond
#print axioms speed
#print axioms Span.margins
#print axioms bounded
#print axioms far_iff
#print axioms outside
#print axioms inside
#print axioms spatial_iff
#print axioms spatial_cost
#print axioms Span.move
#print axioms narrow
#print axioms time_iff
#print axioms temporal_cost
#print axioms wide_late
#print axioms monotone
#print axioms symmetric
#print axioms spatial_at
#print axioms shifted_iff
#print axioms moving_windows
#print axioms label
#print axioms links
#print axioms exposed
#print axioms finite

end LangtonsAnt.SignTrace.Grid.Local.Bridge

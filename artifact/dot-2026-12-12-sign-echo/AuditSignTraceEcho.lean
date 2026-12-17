import SignTraceEcho

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

open Bilateral.Active

example {s z : State} {T U n : Nat} :
    Strip s z T U n ↔
    ∀ a k, 0<k → 4*k+1≤n →
      size s (T+a) (4*k+2)%2=size z (U+a) (4*k+2)%2 := array

example {s : State} {P : Nat} :
    (∀ k, 0<k → ∃ B, ∀ i, B≤i → reel s i k=reel s (i+P) k) ↔ Stable s P :=
  scan_iff

example {s : State} {P : Nat} (hs : Supply s) :
    (∃ T, ∀ i, T≤i → ∀ k, 0<k → reel s i k=reel s (i+P) k) ↔
      ∃ U v, HighwayFrom s U P v := period hs

#print axioms square
#print axioms middle
#print axioms forced
#print axioms no_adjacent
#print axioms no_two
#print axioms Jump.apart
#print axioms pulse
#print axioms opposite
#print axioms somewhere
#print axioms RowsUp.seed
#print axioms RowsUp.walk
#print axioms spread
#print axioms RowsUp.recover
#print axioms RowsUp.extend
#print axioms ArrayBits.up
#print axioms RowsUp.array
#print axioms up_iff
#print axioms array
#print axioms reel_iff
#print axioms scan_iff
#print axioms common
#print axioms period
#print axioms standard

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

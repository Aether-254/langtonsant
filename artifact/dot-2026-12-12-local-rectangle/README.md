# A local crossing test with finite input

Build `LocalFront`, `LocalDelay`, `LocalRectangle`, `LocalPattern` in this
order after `WindowSpeed` and `TenRectangle`, with their existing imports
on LEAN_PATH. No checked roster, future confinement or support condition
is assumed. All previous source files are unchanged.

    for f in LocalFront LocalDelay LocalRectangle LocalPattern; do
      lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
    done

Use the namespace LangtonsAnt.WhiteBarrier.RecordDelay.Local. Let X ≤ Y,
start with x₀ < X, reach x_N ≥ Y, and require  B ≤ x+y ≤ B+11  whenever
X−1 ≤ x ≤ Y through time N. The ant may do anything west of X−1. No
parity condition is imposed. Let D = Y−X, and let

    fee = 2(Y−x₀) + 32 max(D−17,0).

Assume only that the box X ≤ x < Y, B ≤ x+y ≤ B+11 is initially white;
the right edge Y need not be clear. Then:

* `box_delay`, `box_rate`: fee ≤ N+1, in particular 34D ≤ N+543.
* `box_trigger`: if fee + 8 max(D−23,0) > N+1, there is a complete
  six-column canonical bitmap before time N starting at x ≥ X+11,
  including the exact white margin up to (not including) Y. The
  relative floor is B or B+1. `box_pattern` gives the simpler sufficient
  condition 42D > N+727.

A pattern alone imposes no infinite-tail claim on an arbitrary exterior.
If the entire eastern band x ≥ X is initially white, `rectangle_trigger`
and `rectangle_seed` yield a full AtSeed witness, and `rectangle_standard`
gives the standard southeast highway under the same sufficient speed
test. `pattern_standard` also applies if the exterior happens to be
white at the instant of the pattern. No converse or attainability is
asserted.

LocalFront reuses the already checked triangle tables. A below-floor
point outside the guarded columns retains the acceptance witness, rather
than relying on the checker's immediate bottom-wall exit. LocalDelay
reuses all WindowDelay tables without rechecking them. LocalRectangle
removes parity and the last-step slack by using the horizontal arrival
at the first far-edge crossing. LocalPattern proves that whitening columns
from Y onward preserves the observed prefix, and that bit 65 of the
canonical bitmap guarantees its entire footprint was already visible.

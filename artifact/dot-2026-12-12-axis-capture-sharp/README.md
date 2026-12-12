# Sharpness of northeast capture at one cut

`AxisCaptureSharp.lean` proves three concrete finite-board examples with
the same fresh cut X = 0. The initial states and all black coordinates
are specified explicitly. Every state starts at x = −1 facing south.

| Theorem | Initial black cells | Time N | x(N) | East entries through 0 | Standard drift |
|---|---:|---:|---:|---:|---|
| `eighteen_attained` | 7 | 809 | 18 | 7 | (2,2) |
| `seventeen_not_northeast` | 46 | 1015 | 17 | 7 | (−2,2) |
| `eight_not_northeast` | 21 | 1001 | 18 | 8 | (2,−2) |

The seven-crossing test with threshold X+18 is therefore nonvacuous.
Neither X+17 at seven entries nor X+18 at eight entries suffices to
force **northeast** drift. Both negative examples still reach a
standard highway. They are not counterexamples to eventual standardness.

## Proofs

* The packed run checks the finite prefix, including every crossing
  and every visited position. All its steps are transferred back to
  the infinite-board definition; the box does not alter any turn.
* The first example uses the general seven-entry result as soon as
  the two finite observations hold.
* The second board contains a seed beyond x = −4, untouched until
  time 1567. At (−5,1) the ant faces west. A half-turn then places
  the exact forward mask in the verified canonical orientation.
* The third board reaches a southeast seed at (9,−13), facing east,
  at time 851. The proof checks all potential nonwhite seed columns;
  the packed board is white beyond the checked range.

All three are in `LangtonsAnt.FreshPieces.Seven.Rendezvous`.
Run `bash check.sh` with Lean 4.36.0 or pass the absolute release
build directory as its argument. The existing seven-entry certificate
is rebuilt in a temporary directory. Only the release `PackedFinite`
module is needed beyond those dependencies.

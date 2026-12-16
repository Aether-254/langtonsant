# Exact clocks at every shifted zero

Import `SignTraceShifts`, namespace `LangtonsAnt.SignTrace.Shifts`.
Use Lean 4.36.0. Run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceDormant` and all dependencies. The script recompiles
the eight local modules and compares their theorem audit in a fresh
folder. Verify files with `sha256sum -c SHA256SUMS.txt`.

## Input, reset and finite atlas

Assume a finite ant f with a **verified positive physical translation**
and reduced profile r, as returned by `Signature.extract`. Write u for
its least physical start, p for the primitive period, v for the drift,
and d for the signed Hamming step. This is a conditional calculation;
it does not assert that arbitrary initial boards translate.

At shift t the new ant is `f.run t`. The complete board then present
becomes the new Hamming reference. Positions stay absolute. The reset
distance after i further moves compares absolute boards at t and t+i,
**not** the boards at zero and t+i. With this convention, `relative f r t`
is a certified profile of the reset ant (`reset`, `compose`):

* The least translating time is U=u−t with natural subtraction.
* The same p, v, d work at every shift. The contact cutoff L and affine
  onset a are recomputed relative to that shift.
* The **whole reset profile** repeats every p shifts from u. The
  initial boards need not themselves translate on inactive sites:
  `reuse` proves equality of the two reset-disagreement tapes by
  coupling their raw reads. No earlier start of any positive profile
  period is possible (`earliest`) since U is strictly decreasing until u.
  A smaller eventual *period* than p is not excluded.
* `atlas f r` has exactly u+p entries. `lookup r (atlas f r) t` reduces
  t arithmetically and returns the unique profile for every t, even
  far beyond that table. `accessible` and `answers` give its exact
  pose-translation and signed affine laws for all further starts and lags.

## Testing the transient forks

Let X be the set of query sites at **absolute times i≥u**. Membership
is a finite test using the p phase rays. For t<u, `load f r t` retains
exactly the black sites of the board at t which lie in X. Let q be
the absolute query site at u−1. Then `transient` proves:

| At shift t<u | Reset clocks |
| --- | --- |
| Load nonempty | U<a=L |
| Load empty, q white at t | L<U=a |
| Load empty, q black at t | a<U=L |

For t≥u only 0=U<a=L occurs (`translated`). `earlier` and `same`
are finite exact sets of shifts with a<U and a=U respectively.
In particular the cancellation test uses the **snapshot** color at q,
not the raw color read there at u−1.

`transientRows` gives the same comparisons by streaming the original
transient once while updating a filtered list and one bit. The order is
a compared with U; after the u rows, use .gt by default (`fold`). The
filter update is exact even if the finite black list has duplicates.
Starting at a cancellation shift, cancellation persists for one more
transient step iff the present query is neither q nor in X (`persists`).
Thus a whole consecutive interval is determined by the absence of such
events on its internal transitions (`run_iff`). No scan to the last
contact or guarantee of a particular CPU complexity is assumed.

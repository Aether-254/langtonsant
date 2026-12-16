# Per-horizon stabilization of the reset metric

Import `SignTraceLocal`, namespace `LangtonsAnt.SignTrace.Grid.Local`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceBlink` and its dependencies. Ten local modules are
rebuilt in a fresh directory and their axiom audit compared. Verify the
files with `sha256sum -c SHA256SUMS.txt`.

## Exact quantifiers

Write x(i) for the site queried at i and H(a,j) for Hamming distance
between the boards at a and a+j. Fix a period P. `Stable s P` means:
for each horizon n there exists T such that for all a≥T and 0≤j≤n,
H(a,j)=H(a+P,j). **T may depend on n.** This is equivalent to stabilization
of each fixed gap d separately: eventually in i, x(i)=x(i+d) iff
x(i+P)=x(i+P+d). At the same start T the horizon n controls d<n, not
d≤n (`at_start`, `finite`). No uniform start is assumed or deduced in
general.

If the whole reset metric already has some period Q>0 from T, these
per-horizon agreements pull back to full period P from the same T
(`pull`). In particular this applies if Q is a physical translation
period. With finite active ink, eventual physical translation of period P
then follows, possibly starting later (`inherit_motion`). Thus on finite
boards satisfying Stable, absence of a P-translation excludes every
positive translation period (`no_motion`).

## The persistent part

* A **line** (r,d), r<P and d>0, means that every sufficiently late i
  in phase r mod P returns to the same site at i+d. The sites can vary.
  The line has d divisible by 4, but not by P. The arrow from r to
  (r+d) mod P determines d uniquely. These arrows order each component
  of the phase set as a strict chain (`Arc.trans`, `Linked.trans`).
  No stabilization hypothesis is needed for this structure.
* For q dividing P and 4 there are at most P(P/q−1)/2 lines, e.g. 1300
  when P=104, q=4 (`lines`). Hence the offsets admit one common finite
  bound W depending on the orbit and P, not supplied numerically.
* Under Stable and P>0, every line is realized after one common start,
  and every return of positive gap at most W is a line there (`core`).
  Each fixed larger gap range W<d≤n is eventually empty (`desert`).
  Cofinal returns at a fixed positive gap and phase are exactly lines.

## What a failure must look like

A split is a pair i<j of **consecutive visits to one site**, not consecutive
timesteps, with x(i+P)≠x(j+P). No split from a given start is equivalent
to forward preservation of every coincidence there (`detect`). On the
unshifted pair, at the common query j the downward-step indicator of H
is true relative to i, false relative to every reference k with i<k≤j.
On a split the two shifted adjacent indicators are equal (`split_test`).

Assume P>0, Stable and finite support. There is no eventual P-translation
**iff** some fixed phase pair r,t carries splits with i and j−i both
arbitrarily large, where r is terminal and t initial in the persistent
order (`obstruction`). The phases agree mod every common divisor of P and
4; equality of phases is not excluded here. The site and gap may vary.
This identifies the escaping-gap obstruction, not a proof that it is
absent, and does not assert stabilization for arbitrary finite boards.

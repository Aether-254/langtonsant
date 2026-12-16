# Compactness of future-active ink, with first disagreement

Work in `LangtonsAnt.Bilateral.Active.Compact`. Suppose s does **not**
have a physically translating suffix and cofinally many of its
snapshots have ≤ k active marks. A mark at time n is a square black
then and queried at some time ≥ n. No other assumption on the board,
even finite support, is imposed on the starting state.

## One fixed limit along one cofinal set of indices

At each snapshot recenter on the head, rotate to north and erase
black sites never queried from then on. `compact` produces **one**
cofinal selection of times and one finite core in that frame:

* the core has **strictly fewer than k** black sites;
* every core mark belongs to every selected normalized active set;
* for each finite set of points the two bitmaps agree on that set
  at all sufficiently late selected times (`Patch.settles`).
  Equivalently all extra active marks escape every fixed square in
  the moving frame (`Patch.escape`).

Maximize the list of persistent marks while passing to cofinal
subsets. At most k can be retained. Outside this list each fixed
point is active only finitely often in the resulting selection.
The nontranslation assumption and `ActiveFocus.distant` force at
least one extra mark eventually, giving the strict drop. A retained
mark need not be asserted to remain active in the **limit**.

## Finite-prefix locality and finite first contact

Erasing never-queried marks preserves every future pose and read.
For any requested N, checking the finitely many sites queried by
the core in [0,N) suffices to reproduce the first N reads. Thus the
same selected snapshots eventually agree with the core to arbitrary
finite depth (`Patch.continuity`).

An extra mark must eventually be queried in the snapshot that
contains it. Hence the first disagreement with the core is finite
at each sufficiently late selected time. `Patch.breaks` says that
**both** its index and the distance of that contact from the
normalized head tend to infinity. The two paths still have identical
poses there; the site is a new query in both paths, white on the core
but black on the actual run, and the new headings are opposite.

## A conditional consequence for the standard word

`fork` proves either there is a smaller finite-board failure (strictly
below k active marks), or arbitrarily far out one sees arbitrarily
long **finite** exact phase-zero standard read words, each ending in
a white-to-black mismatch. Under `Debit.Floor k` no such smaller
failure exists, so `standard_fragments` gives the second conclusion:
the core is then standard and one common canonical offset works
along the selection. No assertion about infinitely many returns to
that core state, any fixed absolute point, or an actually standard
suffix of s follows. The selection uses semantic future activity,
not a finite-time test.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveFocus` and its dependencies. Both local modules are rebuilt
and all 30 theorem axiom reports compared exactly.

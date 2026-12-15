# Point occupation: affine bounds imply strict gaps

Namespace `LangtonsAnt.RangePower.Root.Shift`. V counts visits to
a single site p among the n queries at times 0 through n−1.
Start at any state. Boards need not have finite support.

## Long blocks with no visit

Set A(w) = 2·3^w + 1. If every block of 2w+1 queries meets p,
then V ≤ A(w) (`occupied`), independently of n. More than A(w)
visits therefore force a block of 2w+1 consecutive misses.

After stripping non-hits at both ends, every query is within w
steps of a visit, so its coordinate sum is at most that of p
plus w. At each forward port the estimate for twice its count
plus one propagates with total coefficient three. Hence the cap
(`diagonal`); only one upper wall is used.

An immediate consequence of empty-block surgery: if a V ≤ b n + K
always, choose w with K < b(2w+1). Then `universal` gives

    [a A(w) + b(2w+1) − K] V ≤ b A(w) [n + 2w+1].

For positive a,b this improves the slope strictly. In particular
a positive rational critical slope cannot admit a bounded additive error.
The earlier `ShiftPoint` packet uses a sharper rectangular cap
for a specific value of w.

## What a critical trajectory must do

Fix c,L > 0. A *strict gap* means there are D > 0 and N such
that D·L·V + n ≤ D·c·n for all n ≥ N in the specified family.
For a fixed orbit and p this means every starting time, not only
the initial prefix. Globally it means all boards and all sites.

* `orbit_affine`, `global_affine`: there is a strict gap iff one
  constant K gives L V ≤ c n + K throughout the family.
* `late`: if the fixed orbit has no strict gap, then for each w
  there are arbitrarily late starts such that, up to

      H = floor(L A(w)/c) + 1,

  every prefix has L V ≥ c n. At some 0 < i < H, one has
  L V(i) ≥ c i + c(2w+1), followed immediately by 2w+1 misses
  still inside the same H queries. Thus the excess forced by
  this test is logarithmic in H. The global analogue `canonical`
  gives a finite-support witness at the origin facing north;
  this witness may depend on w.
* `orbit_short`, `global_short`: it suffices to find one K and
  test the affine inequality only at lengths n < H with
  w = floor((floor(K/c)+1)/2). In the fixed-orbit version one
  may also discard an arbitrary finite set of initial starts.
  In the global version only canonical finite-support starts
  are needed. The resulting strict gap need not preserve the
  particular K used in this test.

These statements do not imply unconditional zero frequency,
existence of a positive critical trajectory, or site transience.

## Replay

Use Lean 4.36.0 with compiled `ShiftWall`, `ShiftCut` and their
dependencies in an absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Four modules rebuild with warnings fatal. The audit compares all
28 public declarations with their supplied axiom reports.

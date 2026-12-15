# Two-ended quiet-key pruning

Import `SluiceMiddle` and open
`LangtonsAnt.BlackCountBound.Sluice.TwoWay`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` on absolute compiled paths
for `SluiceLexicon`, `SluiceDiscount` and their dependencies.
The fresh build compares all public axiom reports against
`axioms.txt`. Verify sources via `sha256sum -c SHA256SUMS.txt`.
There is no dependency on lag alignment.

## A general window lemma

Fix any board and a ≥ W > 0. In [a,a+n), there are n transitions
but n+1 snapshots including both endpoints. M and E count **black**
cache misses and evictions only. A transition with neither is quiet.

For r>0 and 0≤k≤r, cover the W-key at a+i+k for each i with
i+r≤n and all r transitions of [a+i,a+i+r) quiet. The W-key
at t is exactly the read string on [t−W,t). The dictionary need
not cover the other snapshots and may be chosen after the window.
If d entries suffice, every block of d+r transitions has an event:
a quiet such block would give d+1 distinct covered keys, by the
event-free no-repeat theorem. Thus `dictionary` gives

    floor(n/(d+r)) ≤ M+E.

The Lean statement also allows r=k=0; then all n+1 snapshots
must be covered. If n<r, no subwindow needs covering, and the
bound is zero.

## Reversal and the middle snapshot

The one-ended Sluice dictionary deletes terminal holes: a
transition starting there cannot be quiet. For t=j+W reverse
from the query at t (not t+1), covering queries j,…,t inclusive.
`reversed_miss` and `reversed_eviction` prove both exact swaps:
a black miss in either direction iff a black eviction in the
other. The reversed starting key is the reverse-complement of
the original key at t+1. Thus a transition **ending** at the
reverse-complement of a terminal hole also cannot be quiet.

Use r=2 and k=1, covering only the middle snapshot of each
quiet pair (`paid`). In a quiet length-n run these are offsets
1,…,n−1, not the two endpoints. Let I be the number of legal
keys that are neither terminal holes nor reverse-complements
of holes. Then `cost W` = I+2, and `event_bound` gives

    floor(n / cost(W)) ≤ M+E.

For n≤1 the quotient is zero. For n≥1, M+E=0 implies n≤I+1
(`deadline`). This is an upper bound on quiet duration, not a
claim of optimality.

## Exact dictionary counts and the additional saving

Write L for the legal W-word count, H for the one-ended omitted
keys, and J = `(margin W).length` for the **source-only** keys,
excluding overlap with terminal holes. The earlier one-ended
denominator is D = L+1−H.

    cost + H + J = L+2,       cost + J = D+1.

The extra net saving relative to D is J−1. `guarantee` uses
the black-black ORCHID gate to prove J ≥ B(floor((W−1)/2)),
where B is its two-state bridge count with the larger menu.
In particular J ≥ 2^floor((W−1)/2); `rate` also gives
61·106^k ≤ 80·47^k·J at k=floor((W−1)/2).

* W=1: cost=D=2 and J=1.
* W=2: cost=D=3 and J=1, with a two-transition quiet witness.
* Every W≥3: cost < D (`threshold`).

The computable `swift` estimate is
`rounded W + 1 - 2^((W-1)/2)` using the one-ended closed
denominator. It satisfies cost ≤ swift ≤ rounded, with strict
second inequality for W≥3. `closed_bound` uses swift in the
event inequality. No ratio improvement or strict quotient
increase on every finite window is asserted. `signed` keeps
the actual live-cache change; `finite` and `finite_prefix`
specialize to finite black populations.

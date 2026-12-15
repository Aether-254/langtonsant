# Fast transitions between parts of a high-occupation patch

Entry point: `import RelayFinite`, namespace
`LangtonsAnt.RangePower.Root.Adaptive.Relay`.
Requires the previously checked `CriticalUniform` and its dependencies.
Run `bash check.sh` with those .oleans on LEAN_PATH (Lean 4.36.0).
The audit checks each public theorem, including the finite shape generator.

## Finite-window bounds

Let V(A) count queries in a window of n moves at one fixed patch A.
The patch and a partition P,Q may be selected after observing that
window. They do **not** vary within it. No finite-support hypothesis,
restriction on re-entry, or uniformity over prefixes is needed.

Between two consecutive hits of A, call a switch P→Q fast if the
target is at most d moves after the source. Both source and target
must be in the window. Let F(d) count these directed transitions and
B(d) count both orientations. If on every board and horizon
a V(P) ≤ b n + H and a V(Q) ≤ b n + K, then:

* `directed`: a V(A) ≤ b n + (H+K)(F(d)+1) for H+K ≤ b d.
* `undirected`: a V(A) ≤ b n + K(B(d)+1) when H=K ≤ b d.

Split at the first switch of the indicated kind, keeping its target
for the remaining window. In the first estimate the earlier segment
only hits Q then P. In the second it hits a single side. At a slow
switch the intervening empty gap pays the corresponding intercept(s).

Assume `Valid m a b K` and b>0. Let d=floor(K/b)+1,
C=`cap m d`, g=b d−K>0 and T=a C d. For **each** split of A into
two parts of lengths at most m, the single threshold b n ≤ a V(A)
forces both

* `directed_freq`: g n ≤ 2 T(F(2d)+1), in either chosen direction;
* `both_freq`: g n ≤ T(B(d)+1).

These are time counts of fast transitions, not counts of distinct
endpoint pairs. The strict gain for each side comes from the adaptive
patch gap theorem. The resulting constants need not be small.

## Spatial reduction

When A has at most m+1 entries and b n + K < a V(A), `excess` gives
a `Network` at budget D=ceil(K/b). For the weaker threshold
b n ≤ a V(A), `prominent` gives a network at budget d once g n > T.
In a network each partition with shorter lists on both sides has an
edge between the sides. For an edge p,q at budget D, twice each
absolute coordinate difference is at most D plus 0 for equal
checkerboard colors, or D plus 1 for opposite colors.

`Network.order` starts with any anchor and attaches each new point
to an older one by such an edge, preserving length and membership.
A growth has no repetitions. Each axis span is ≤ m ceil(D/2) and
the **sum** of the two spans is ≤ m D, even if different points
attain the four extrema (`Network.spans`).

## Testing the next cardinality

Under the same hypothesis `Valid m a b K`, b>0, `shapes_iff`
reduces `Uniform (m+1) a b` to the following test:

For every canonical board t and every patch in the explicit finite
list `grow O (cutoff b K) m`, some prefix satisfies a V(A)<b n.

`grow` enumerates exactly the rooted growth lists of length m+1,
possibly with redundant orders. This is a finite **shape** reduction,
not a finite decision procedure for the uniform strict slope: boards
can be infinite and there is no specified universal deficit deadline.
`growth_echo_iff` has the corresponding recentered-limit version
for one fixed orbit. `obstruction` puts all the fast-transition
bounds and arbitrarily long simultaneous misses at arbitrarily late
times on one full-prefix witness when the strict slope fails.

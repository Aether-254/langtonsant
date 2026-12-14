# Four-quadrant pressure and connected high-occupation sets

Write V(q) for queries of q during any window of n steps, excluding
the terminal pose. The initial board, heading and starting time are
arbitrary. The main namespace is `LangtonsAnt.RangePower.Root.Cone`.

Let A be any list of at most m sites, with p in A. Every site **outside**
A and edge-adjacent to A is assumed to have V ≤ K. Nothing is assumed
of other exterior sites, the number of re-entries or the shape of A.
Repetitions count toward m. K may be zero.

Define the following integer functions (the subtraction m−1 floors at zero):

    c = floor((m−1)/4)
    b = floor((m−1)/2) mod 2
    F(m) = max(1 + b (2^(c+1) − 1), 1 + (b+2) (2^c − 1))
    T(m,K) = 1 + 2 (2K+1) F(m)

* `bound_le`: **V(p) ≤ T(m,K)**. In particular F(m) ≤ 3·2^c.
* `boundary`: without the rim assumption, V(p) > T(m,K) forces a
  rim site q with V(q) > K and V(p) ≤ T(m,V(q)).
* `cloud`: without a proposed patch, the same test gives **m+1
  distinct edge-connected sites**, including p, each within Manhattan
  distance m of p, each satisfying both inequalities. The bound is
  always relative to p; it does not compound along a chain.

| m | T(m,K) |
| ---: | ---: |
| 4 | 8 K + 5 |
| 8 | 16 K + 9 |
| 12 | 40 K + 21 |
| 20 | 184 K + 93 |
| 40 | 6136 K + 3069 |

For example `thirteen_hot` produces a cloud of thirteen when
V(p) > 40 K + 21. In the same rim-only setting at m=11 and K ≥ 1,
the earlier PatchCloud price is 384^16·K. Here the bound is 40 K + 21.
The old price is subexponential and eventually better; neither bound
is claimed optimal.

## Proof

Trim through the first p query and discard from the last p query on.
In the remaining interval every forward edge in the northeast quadrant
has at least as many recorded ports at its far end as at its near end.
The edge-current inequality propagates a port with coefficient one
straight ahead and two across a turn, plus one. The two excluded root
queries are restored only once.

For a closed cone containing h list entries, the backward-facing port
plus K+1 is at most (2K+1)·2^h. A forward step removes the current site
and also removes the unused child, if present. If only one child is
in A, the other port is at most K. Along either bounding ray, exploit
the coefficient one instead. With a sites on the two open rays and d
strictly interior, this gives

    V(p) ≤ 1 + 2 (2K+1) [1 + a (2^(d+1) − 1)].

Reflections with complementation permit the same estimate in all four
quadrants. Summing their scores 2d+a counts every non-root list entry
twice. One quadrant therefore has 2d+a ≤ floor((m−1)/2). Optimizing
over that budget gives F(m).

## Replay

Use Lean 4.36.0 and compiled `PatchCloud` and its dependencies.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks six strict modules and compares all 39 public theorem
axiom reports.

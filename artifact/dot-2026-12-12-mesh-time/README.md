# Temporal bounds for complete walls with bounded gaps

Namespace `LangtonsAnt.Picket.Mesh`. A set D of integer coordinates
has gap at most g if it intersects every g consecutive integers.
Consider the first n queries (times 0 through n−1). Let K count visits
**with multiplicity** to columns indexed by D, or separately to rows
indexed by D. Let M count **distinct** queried cells black on the
starting board. The board need not have finite support.

## Bounds

* Gap at most two: `linear` gives n ≤ 2K + 2, by alternating axes.
  The endpoint correction is necessary (`endpoint`).
* `rate` gives n < (c·(K+M+1))^e for each line in this table:

  | Maximal gap | m | Exponent e | c |
  |---:|---:|---:|---:|
  | 5 | 0 | 2 | 161 |
  | 7 | 1 | 3 | 6743 |
  | 9 | 2 | 4 | 5700 |
  | 11 | 3 | 5 | 5154 |

  No optimality or positive temporal density is claimed at these gaps.
  There is no periodicity assumption. With finite initial support,
  `growth` gives a single bound on the time to exceed a prescribed
  visit count for **every** qualifying choice of D, on each axis.
  `modular` specializes this to every residue of every modulus ≤ 11.

For an arbitrary m ≥ 0 and gap at most 5 + 2m, let T be the number of
distinct cells queried. The sharper `mixed` bound is

    n < (30T+27) · (K+1)                      if m = 0,
    n < (30T+27) · (4T+1)^m · (K+4T+1)        if m > 0.

In fact T can be the length of any covering list (`time_cover`,
column orientation). For m ≤ 3 the earlier local projection theorem
eliminates T using T ≤ 861K + 817(M+1), giving `paid` and then
the power bounds above.

## Mechanism

Thicken the walls by m columns on each side. The enlarged set meets
every five consecutive indices. A segment missing it cannot cross
between complementary components and thus stays in four columns.
The four-column ink bound limits each such segment to 30T+26 queries,
even after a restart on a modified board (`encounter`, `blocks`).

To pay for the thickened set, apply the neighboring-column current
estimate to each covered point. If V counts visits in a halo of
radius j, visits in radius j+1 are at most T·(4V+14T+2). Adding the
offset 4T+1 yields the geometric factor in `propagate`.

## Moving time origin

For the window [t,t+n), count K inside that window only. In place of M,
`window` permits a debit made up of two disjoint sets of distinct sites:

* window sites also queried strictly before t;
* window sites never queried before t and black on the original board.

Thus the order in time of the earlier visits and their multiplicities
are immaterial. `suffix` upper-bounds the debit by the previous distinct
range plus a cover of all original ink. `strip` applies the explicit
powers to visits outside any W consecutive columns or rows, W ≤ 10:
the exterior coordinates have gap at most W+1.

## Replay

Supply an absolute colon-separated path with `ClipGaps`, `TimeRing`
and all transitive dependencies already compiled using Lean 4.36.0.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Six modules are rebuilt in a fresh directory with warnings fatal.
The script compares all 29 public theorem reports to `axioms.txt`.

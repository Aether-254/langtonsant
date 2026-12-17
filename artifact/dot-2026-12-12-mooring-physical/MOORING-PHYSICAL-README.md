# MOORING: what the actual positions of the marks cost

Import `MooringVerified`, namespace `LangtonsAnt.Foreland.Mooring`.
Every result applies to **any** starting board, even one of infinite
support. Start the chosen window at state s, take N steps, and inspect
positions at any times from 0 through N. For charging purposes a site
is active only when initially black at s and queried at a time **strictly
before** N. In particular a black read caused by a later flip need not
be an active site. The same site need not be counted twice.

For the observed positive x excursion r, the algorithm `gaps s N r`
splits the interval from the initial x to initial x+r at exactly the
distinct x-coordinates of active sites strictly between the endpoints.
The positions of both endpoints are free of any exclusion. `lateral`
and `pieces` identify all the cuts and their number: at a maximum, the
number of positive stretches is the size of `front s N` plus one, or
zero when r=0. The algorithm does not require the contacts to occur in
column order, or every initially black cell of those columns to be used.

For each length u, let `fee u = FreshPieces.due u + 4(u−13)₊`. Then
`invoice` sums the fees at the actual contact locations. `quota` is the
minimum with only r and the number of stretches supplied, proven
separately in MOORING. For an excursion observed by time N:

    quota ≤ invoice ≤ outward crossing flux over N steps.

The right inequality is physical. On each open gap (U,V), consider the
two first arrivals. Prior to U the head was strictly west of U. From
first U up to but **excluding** first V, no queried site strictly east
of U could already have been marked by the earlier trace or be black
on the initial board. Thus the fresh-side crossing argument applies
without erasing the first read at U. Summing these disjoint time
intervals proves the inequality. `two_sides` also allows additional
cuts if every open gap passes the same criterion.

Let E,W be the two direction invoices at arbitrary observation times
i,j ≤ N in either order, using the half-turn for W. `physical` states

    4(E+W) + phase(s) ≤ N + 2|Δx| + phase(s after N).

Here Δx is the **terminal** displacement. `physical_equal` characterizes
equality of the analogous count-only bound: on each side all its
stretch lengths must share one supporting line AND the actual flux
must exactly match its own invoice. Optimal arithmetic placements
alone do not imply that a trajectory physically attains the bound.

Finally `full_board` prices all four directions simultaneously, at
four independently selected observation times on the same board.
Adding the quarter-turn version cancels the two phase terms:

    2(E+W+North+South) ≤ N + |Δx| + |Δy|.

Dependencies: MOORING through `MooringOptima` and CAPSTAN through
`CapstanVerified` (the latter uses the existing `AxisTenTransfer`
fresh-side theorem). No new numerical search.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MooringOptima`, `CapstanVerified` and their transitive imports on LEAN_PATH. Compile all 10 modules in manifest order. All 43 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c MOORING-PHYSICAL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MOORING-PHYSICAL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 43
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

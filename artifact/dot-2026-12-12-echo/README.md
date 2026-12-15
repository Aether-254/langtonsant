# Yes, no, or genuinely undecided from a finite color tape

Import `EchoCheck`, namespace `LangtonsAnt.Pigment.Echo`. This
strengthens the positive certificates in the Ledger packet.

The input is a genuine prefix of n read colors at indices 0 through
n−1, from an unknown finite initial state with **at most C** black
points. In the theorem statements the representing list has no
duplicates. No radius, location or incoming direction is supplied.

* `fixedTest T P C xs`: position and heading translate from T with
  specified positive period P, for some drift.
* `rangeTest T B C xs`: the same with some positive period ≤B.
  Starting translation at or before T is equivalent to starting
  at T here. Neither problem permits unbounded future onset.

## Exact semantics

`fixed_complete` and `range_complete` prove three outcomes:

* `some true`: every realization within the cap satisfies the target.
* `some false`: no realization within the cap satisfies it.
* `none`: there is a positive realization and a negative realization.
  Both may be chosen with **exactly C marks**, the actual initial
  position and heading, and matching reads and poses for the whole
  observed prefix, including the pose after the nth move.

Thus the same test works unchanged if the exact initial count C
and incoming pose are known. A definite answer is permanent
(`Complete.monotone`).

`fixed_limit` and `range_limit` characterize every genuine start.
Negative starts eventually receive a definite no; no uniform
negative deadline is claimed. A positive start receives yes exactly
when the first n reads have queried C *different initially black*
points. It stays undecided forever iff the start is positive and
either the cap exceeds the actual count, or an initial black point
is never visited. With **exact count given** only the latter
obstruction remains (`fixed_exact_count`, `range_exact_count`).
The opposite realizations in an undecided case may depend on n;
this is not a single pair with equal infinite read streams.

## Computation

For each candidate period p, enumerate completions only of the
missing portion of the first T+p reads. This can be exponential in
max(0,T+p−n); there is **no bit search** once n≥T+p. A positive
continuation must repeat its block. Compute the normalized drift
from that block. For Manhattan drift length L, only the first
T + floor((p+L)/(2L))·(p−L) candidate reads are needed to recover
all active initial ink. The reconstructed state must obey the cap,
replay the full observed tape, and pass the independent footprint
checker. These checks remain mandatory for invalid candidate words.

## Replay

Lean 4.36.0. Prebuild the Ledger packet through `LedgerCheck` with
its dependencies. The first ten sources need only the lighter
Ledger modules listed by their imports. Use absolute dependency
directories for `prior_olean_paths`. All 11 sources are in build order.

```bash
set -euo pipefail
sha256sum -c ECHO.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < ECHO.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 36
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 36 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

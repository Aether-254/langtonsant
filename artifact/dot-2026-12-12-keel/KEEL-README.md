# KEEL: four active cells at any distance suffice

Import `KeelFour`, namespace `LangtonsAnt.Pigment.Keel`. This delayed
graft uses no width-fourteen numerical table or period-104 classification.

## What is forced

Given **any finite starting board and pose** f and arbitrary N,R, `lift`
gives a finite board g with the same starting pose and unchanged old
ink. Its initial black list is the old list followed by exactly four
pairwise distinct new cells not already black. All four lie outside
the closed Chebyshev ball of radius R about the origin.

Use K = max(R, initial radius, initial head norm + N). At the first
exit t>N from the closed radius-K square, rotate so the exiting move
points east; write the exit site as (K+1,Y). **Relative to that site**,
the four additions in rotated coordinates are

    (0,−1), (1,1), (2,2), (1,3).

All are in shells K+1 through K+3. Both runs agree in reads before t,
including the requested N-read prefix, and in poses through t. The new
run thereafter never goes behind the exit line. All four additions are
queried, at offsets 1, 22, 32 and 58. A translating pose with lag 104
is guaranteed from t+207, and a standard phase-zero anchor from t+309.
These times need not be earliest. `distant` gives just the extension.

For a prefix of length N of any physical read stream, even from an
infinite board, let p be its minimum initial-ink price. `any_price`
gives a standard extension of exact **minimum** price D for each D≥p+4.
`accumulation` puts every stream of minimum price ≤C in the derived set
of standard streams of minimum price D for D≥C+4. Neither asserts
fixed-cap density or standardness of the unmodified board.

## Why the whole future is protected

`KeelData.checked` verifies the first 207 queries from the four-site
template, the four displayed hits, and the pose (7,2) facing north at
time 207. A clockwise rotation gives an east-facing seal at (2,−7).
The seal check tests *all* listed black sites against the live region
and requires all prescribed dots. Every later query stays within its
infinite live strip, whose y-coordinate is at most −7+3 = −4. In the
original template this means x≥4. Thus x≥0 holds for the entire run;
there is no hidden clearance assumption on the old side of the exit.
`Dock.Template` transfers this run to the first exit exactly.

This is a delayed construction. It does not conflict with the price
13 minimum for **immediate** protected lag-104 launches. No universal
lower bound on the number of distant edits is asserted.

## Replay

Lean 4.36.0. Prebuild `DockOutcome`, `DockTail` and their transitive
dependencies. Files in the manifest are in build order. The 19 audit
reports use only ordinary axioms.

```bash
set -euo pipefail
sha256sum -c KEEL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < KEEL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 19
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

# PENNON: an unconditional 20→38 obstruction and a conditional rate of 28

Use one fixed quarter-turn chart on a finite initial board. Height
is x+y in that chart. A span begins at a first hit of H heading
east, with H strictly above twice the initial radius plus three,
and ends at the first hit of H+2, also heading east.

## Local result

`Pennon.gap` in `PennonPair` proves that if the span takes
exactly 20 updates, the next span **if it occurs** takes at
least 38 updates. The q₂=3, q₃=1 branch consumes two specific
black cells through the lower bend. Their white outputs reappear
in the next record chart at (−3,−1) and (−3,−2). This recovers
the TERN receipt without any ten-update premise. The ≥34 bound
from BRAIL and the two SPAR obstructions finish the proof.
No attainment claim is made.

## Conditional rate

`Pennon.Isolated f K` requires every span starting above K with
gap <24 to have gap 20. As soon as K≥2·radius(f)+3, this gives
the BOOM tariff c=28, d=8: each short gap (<28) followed by
another costs ≥58 combined (20+38 or at least 24+34), and a
terminal short gap costs ≥20. By MAST, if `Quay.Direct f 2`
fails there is one such threshold for all four charts. This is
a sufficient condition, **not** a claimed equivalence; there is
no assumption that such a failure is known to occur.

Under this failure hypothesis, `Pennon.window` gives one K
such that for every starting first-east record above K at t and
every v≥t, the signed height increment y satisfies
**14 y ≤ v−t + (8 if y is even, −5 otherwise)**. The endpoint
need not be a record. `Pennon.frontier` assumes only that
every time before t has height <H for a level H>K. Measuring
y relative to H, the even correction remains 8; for odd y
it is −5 if (H+1) mod 2 equals the chart's axis parity, else 21.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TernLoop`, `TernPair`,
`SparPair`, `BrailNext`, `BoomLedger`, `BoomFront` with all
transitive imports on LEAN_PATH. Compile six files in manifest
order. All 13 printed reports use subsets of propext,
Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c PENNON.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < PENNON.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 13
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

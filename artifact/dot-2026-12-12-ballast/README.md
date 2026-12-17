# BALLAST: weighted train cost under local entry hypotheses

Keep one finite initial state f and one fixed quarter-turn
chart r for the entire train of consecutive first-east records.
Write X,Y for the coordinates after inverse rotation, H=X+Y,
and S=14H+2X=16X+14Y. All differences are signed.

`Ballast.Rule` requires a threshold K at least twice the
initial sup radius plus three. At every record above K in
each chart, any gap k to the next first-east record two levels
higher must be 20 or at least 24. For k<28, if a further span
exists the next source must have the three-count Bare receipt,
and after k=20 the further gap must be at least 36.

Under exactly this rule:

* `Rule.terminal` shows every train starting above K is settled
  (ΔS≤Δt), or is an actual settled prefix followed by one
  unmatched gap below 28.
* `Rule.law` supplies the `Law` interface: ΔS ≤ Δt+8 over
  every such train. KEELSON pays all gaps of at least 28
  individually, shorter gaps together with their successor,
  and at most eight unpaid updates at the end. No overlapping
  charges are used.

This is an abstract weighted train estimate. Establishing the
rule from the failure of arbitrarily distant two-mark edits,
and passing from a train endpoint to any time, are separate.
There is no claim that an orbit without such edits exists.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TackTrain`, `KeelsonLocal` and their transitive imports on LEAN_PATH. Compile all 3 modules in manifest order. All 5 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c BALLAST.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BALLAST.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 5
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

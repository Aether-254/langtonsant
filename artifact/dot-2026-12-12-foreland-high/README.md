# FORELAND high-record adapter

The additional LANYARD bridge is separate from the generic
window theorem to avoid pulling record machinery into unrelated
downstream uses. Import `ForelandVerified` and `ForelandHigh`
and pass `LangtonsAnt.Foreland.Verified.eastern` as the first
argument of `LangtonsAnt.Foreland.high` or `.train`.

* At any actual high first-east record in a signed chart, to any
  later observation, **21ΔH ≤ Δt + cost 21**.
* Over a genuine N-span block of high first-east records separated
  by two levels each, **42N ≤ Δt + cost 21**.

The allowance is universal, independent of support and of the
starting time. It is huge. Use the earlier 28-per-pair RIGGING
bound with its much smaller +18 allowance for short segments.
There is no claim of realization of the limiting slope.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `ForelandDiagonal`, `LanyardWindow` and their transitive imports on LEAN_PATH. Compile all 1 modules in manifest order. All 2 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c FORELAND-HIGH.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < FORELAND-HIGH.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 2
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

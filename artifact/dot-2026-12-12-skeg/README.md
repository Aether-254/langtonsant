# SKEG: diagonal speed 1/12 or a short-gap SILL opening

Import `SkegInstall`, namespace `LangtonsAnt.Pigment.Skeg`.
Fix a single quarter-turn chart r. Let Lᵢ be the signed sum X+Y
of the head coordinates in this chart at time i. For a finite f,
start at `Tack.High f t r o`: the first hit of Lₜ is from the west
and Lₜ>2·radius(f)+3 (initial sup radius including the head).

## Local alternative, no global obstruction assumed

`Opening f r t b` means there are consecutive first east records
in this chart at times t≤i<j≤b, on levels two apart, with a gap
j−i<24 and **SILL vacancy at j**. In particular, gap 20 does not
qualify. This test concerns the original orbit only.

* For a train ending at u after n increments, `train` gives
  Opening through u or t+24n≤u+4. Absent an opening, every gap
  below 24 is exactly 20 and a following gap pays at least 28.
  Only a final unmatched 20-gap can incur any debt (`score`).
* For arbitrary v≥t and y=Lᵥ−Lₜ, `window` gives Opening through
  v+((max(y,0)) mod 2), or

      12·y ≤ v−t + (4 if y is even, −7 if y is odd).

  The sole extra update is for the first unaligned hit, which
  must turn east on white. When y≤0 the bound is automatic.
* In particular, excess 12·y>v−t+4 supplies an opening through
  v+1. `install` uses its actual SILL receiver to prove a two-site
  initial edit, preserving N reads and placing the additions
  beyond sup radius R if N≤t+8 and 2R≤Lₜ. This certifies the
  edited trajectory, not a highway on the original.

## Conditional all-high bound

`conditional` proves that if Quay.Direct f 2 fails, a uniform
threshold K exists beyond which the displayed inequality holds
for every first east record and all later times, in every chart.
Failure of a local test does not imply failure of Direct f 2.
This packet does not assert an unconditional rate of 1/12.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MastWindow` and `FinDelay`
with transitive imports. Three modules in manifest order, ten
strict audit reports using only the ordinary three axioms.

```bash
set -euo pipefail
sha256sum -c SKEG.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SKEG.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 10
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

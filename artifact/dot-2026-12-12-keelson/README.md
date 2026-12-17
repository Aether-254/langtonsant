# KEELSON: local horizontal cost of a fresh two-level span

Use a finite initial board and a single quarter-turn chart
throughout. X and Y are the coordinates **after inverse rotation**
(`Tack.X`, `Tack.Y`), so H=X+Y. A span goes from the first
east arrival at level H, strictly above twice the initial radius
plus three, to the first east arrival two levels higher.
Write k for its duration and ΔX for the signed endpoint change;
no monotonicity of X or Y is assumed.

* `Keelson.credit` gives 2ΔX ≡ k mod 4. An earlier contact with
  the closing pivot occurred at least ten updates before the
  second record. The displacement equals the horizontal coordinate
  of that pivot in the starting frame, **plus** one.
* `cap` gives 2ΔX ≤ max(2,k−28). For k≥28, `large` sharpens this
  to 2ΔX ≤ k−28, using the residue at the threshold. In particular
  ΔX≤0 for k=28. Equivalently `singleton` gives
  14ΔH+2ΔX ≤ k for any k≥28.
* `bare` improves the cap to max(2,k−36) when the pre-read
  profile at the start has q₂=3, q₃=q₄=0. Here qᵢ counts visits
  before the record at relative position (−i,i−3).
  For this receipt `reserve` gives 2ΔX ≤ k−32, and `full` gives
  2ΔX ≤ k−36 if k≥36.

For `Eligible` gaps (k=20 or k≥24), `floor` leaves at most
eight updates unpaid on the 28+2ΔX charge. If also k<28, the
two-span `pair` pays both charges whenever a successor is
supplied with the three-count receipt and, for k=20, duration
at least 36. All these are local statements. No global
exclusion of two-mark edits is required here; conversely
the unrestricted floor or pair without the specified local
premises is not claimed.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `TernShadow`, `WakeRoster`, `SparAnchor`, `ReeveBare` and their transitive imports on LEAN_PATH. Compile all 7 modules in manifest order. All 19 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c KEELSON.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < KEELSON.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 19
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

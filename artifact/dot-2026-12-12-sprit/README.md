# SPRIT: an eighteen-update span forces at least 42 updates next

Assume a finite initial board in a fixed quarter-turn chart.
The first visit to level H=x+y heads east and H strictly exceeds
twice the initial radius plus three. The first visits to H+2 and
H+4 are also east records. If the first two visits are separated
by exactly 18 updates, `Sprit.forty_two` in `SpritVerified`
proves that the second and third are separated by at least 42.
No inference of arrival, attainment or an edit is intended.

Two cells in the WAKE switch loop become black and transfer to
(−3,−1) and (−4,−1) relative to the second record. At 20 updates
after that record the ant is heading west at (−4,0); its color
has not been assumed. **Both** branches return there facing west
at update 28 on a black cell and depart south. This differs from
the two-white transfer in TERN and PENNON. The proof uses the
shared 38 obstruction, transports the clear base bit using
RUDDER, then uses the BOOM and REEVE obstructions. The partial
bounds ≥38 and ≥40 are separate lemmas `gap` and `forty`.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `WakeRoster`, `TernShadow`,
`PennonWhite`, `TernPair`, `SparWhite`, `PennonPair`, `BoomExtent`,
`YokeLow`, `BoomPair` and `ReeveTen` and their transitive imports
on LEAN_PATH. Compile ten modules in manifest order. All 16
reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c SPRIT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SPRIT.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 16
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

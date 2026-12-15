# A headless 104-phase decoder

Import `DialForecast`; namespace `LangtonsAnt.Pigment.Dial`.
The inputs to `decode f ps` are a finite **initial** configuration
and a list of all current black sites from its orbit. Order and
duplicates do not matter. Nothing specifies the current head, current
heading, or observation time. A returned label contains an offset
`i : Fin 104`, a rotation `r` and a translation `v`. The placement
first rotates, then adds `v`; offset zero is phase two of the
certified word, heading east in these coordinates.

* `decode_iff`, `unique`, `Witness.sound`: any successful match is
  unique and proves eventual standardness immediately.
* `forecast_eq` computes the present and every subsequent position,
  direction and read color from the label. For successful reports
  from the **same** orbit, `delay_eq` computes the signed elapsed
  time: `52*(v₁.x−v₂.x)+i₂−i₁`. In particular a successful report
  cannot occur at two different times (`one_time`).
* `identified`: eventual standardness iff some snapshot is accepted.
  `stable`, `regular`: all sufficiently late genuine snapshots of a
  standard orbit decode, advancing through the 104 labels with the
  prescribed shift at each wrap. There is no effective bound on the
  cutoff, no negative decision from a failed test, and no assertion
  that every finite orbit is eventually standard.

## The smaller, local report

At a specified placement, the initial head must satisfy `x < −1`,
`y > 4`, and the initial board must be white on the stripes through
the two ends of the indicated incoming edge. The current observation
`Report` needs exact colors only on `Active i`: those stripes, all
remaining read positions from offset i through 103, and the next
live half-strip `SeedLive 2 (−2)`. Every listed stencil point is
black and **all other active sites must be white**. The crude proven
size bound is 1 to 154 distinct black points (`stencil_length` and
`stencil_nodup`), not a bound on the number of white exclusions.
`probe_sound` uses just this local report after coordinates have
been normalized. A matching subset of arbitrary black points or
an unverified observation does not suffice.

Signed residues of the indicated stripes fix the incoming midpoint.
Of its two possible poses, the reversed one would return to the
old head, contradicting the coupled forward trajectory. All later
reads are inside the observed set. Exact recovery in the other
direction uses the earlier six-block history of a standard track.
A canonical finite state generates the stencils, but no unverified
output of running it is used in the proofs.

## Replay

Lean 4.36.0. Direct external imports: `EightVerified` (eight-layer
packet), `SealReach` (seven-layer packet), `SealCrown` and
`SealReadout` (24-site packet). Prebuild them and their transitive
dependencies, then set `prior_olean_paths` to those absolute paths,
colon separated. The eleven local sources are in build order in
`DIAL.SHA256SUMS`. In Bash:

```bash
set -euo pipefail
sha256sum -c DIAL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < DIAL.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 58
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 58 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. The numerical span-fourteen certificate is not imported.

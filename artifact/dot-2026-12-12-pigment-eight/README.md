# Every late snapshot: eight black-border layers

Import `EightVerified`; executable `LangtonsAnt.Pigment.Eight.signal`,
theorems in `LangtonsAnt.Pigment.Eight.Verified`.
For any finite initial black set, `stabilizes` gives a cutoff after
which **every** displayed frame has signal true iff the orbit is
eventually standard. This is a status signal at all late times,
not the once-per-104 phase pulse from seven layers.

The only input to `signal` is a list of black coordinates. A valid
`Seal.Shell 8` shows all black cells in the eight outermost rows or
columns on each side of the current black bounding rectangle. It may
include extra genuine black cells and repetitions in any order.
Neither head, direction, initial state nor observation time is input.
`trimmed` uses `Seal.border 8` on any exact full black list.

* `positive` needs a genuine observation of the specified orbit.
  Twice the initial infinity-norm radius, including the original
  head and black set, must not exceed the displayed extent.
  `witness` gives the corresponding existential characterization.
* `transfer` and `common` compare shared displays on two finite
  orbits, even when the heads, interiors and times are different.
* There is no effective bound on the cutoff, no negative certificate
  from a single arbitrary frame, and no claim that every orbit is
  eventually standard. Eight is sufficient; no minimality is asserted.

Two signed stripe probes recover the midpoint of the incoming edge.
Of its two orientations, a successful guarded lookahead (at most 103
updates, followed by a live-stencil check) must be the actual one:
the other is the first step of exact time reversal and must return
to the starting side of the gate. The footprint of the canonical
104-step block then supplies completeness. No strip-classification
table is needed.

## Replay

Lean 4.36.0. Prebuild `FrameProbe` (including `FrameRim`),
`SealRepeat` (including the seven-module seal packet), and
`SealBorder` from the seven-layer package. Put those directories
and their transitive dependencies on the absolute colon-separated
`prior_olean_paths`. No 24-point chart module is required. The
source-only manifest gives the seven local files in build order.
From this directory with Bash:

```bash
set -euo pipefail
sha256sum -c EIGHT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < EIGHT.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 34
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 34 printed audits used subsets of `propext`, `Classical.choice`,
`Quot.sound`. The 104-step footprint checks in `EightVerified` are ordinary kernel
reductions. No numerical span-fourteen table or native oracle is used.

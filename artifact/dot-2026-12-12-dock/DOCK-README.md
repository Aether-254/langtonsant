# DOCK: thirteen new active cells at arbitrary distance

Import `DockLower`, namespace `LangtonsAnt.Pigment.Dock`. The nine
sources in `DOCK.SHA256SUMS` are listed in build order.

## Extension

* `lift f N R`: start with any finite board, pose and list ordering.
  Keep the old list and append precisely 13 pairwise distinct new sites
  outside the closed origin-centred Chebyshev ball of radius R; all 13
  are actually queried. No previously black cell changes. Keep the
  initial pose and all N reads (indices 0 through N−1). The new ant
  agrees up to a first exit at time t>N from a sufficiently large
  square. Its pose translates every 104 steps starting at t, stays in
  the forward half-plane of the incoming direction, and has a canonical
  `StandardHighwayFrom` anchor at t+24. Neither time is claimed earliest.
* `any_price`: any N-read prefix from any board (including infinite
  support), of minimum initial ink p, has a standard extension of
  **minimum** initial ink D for each D≥p+13. `accumulation` puts every
  stream of price ≤C in the derived set of the standard streams of
  exact minimum price D whenever D≥C+13. This is a bounded slack result,
  not density at a fixed cap. It does not prove that the original
  finite board eventually has a highway.

## Protected immediate class

`Protected` means every future query is on or ahead of the line through
the initial site normal to its incoming heading. `four_way` characterizes
this condition for *immediate canonical cyclic* reads `Fuse.Signal s i`:
the possible offsets in the `Seal.hue` convention are 0, 75, 77 and 78
(respectively 2, 77, 79 and 80 relative to `standardColor`). Their
minimum active initial ink prices are 14, 15, 14 and 13, respectively:
`candidate`, `others`, `Fuse.Signal.lower` and `at_phase`. The
reduction checks the whole read footprint including its infinite
tail, not just planted black sites. Any finite list covering the
forward-half-plane ink has length ≥13 (`half_price`); equality forces
phase 78. For a complete finite launch list of length ≤13, `forced`
fixes the configuration up to a rotation and translation.
No lower bound here concerns an arbitrary transient, an unprotected
launch or the number of additions needed in general.

## Replay

Lean 4.36.0. Prebuild `FuseTranslation`, `GraftDensity`, `GraftLimit`
and their transitive dependencies. This packet uses neither the external
period-104 classification nor a width-fourteen table.

```bash
set -euo pipefail
sha256sum -c DOCK.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < DOCK.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 59
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

Of 59 reports, `Dock.aims` uses no axioms and the remaining 58 use
only subsets of `propext`, `Classical.choice` and `Quot.sound`.

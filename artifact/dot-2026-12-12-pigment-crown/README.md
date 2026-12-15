# A 24-point silhouette and exact placement search

Import `SealFind`; namespace `LangtonsAnt.Pigment.Seal`.
`crown_iff` proves that a finite-support orbit is eventually standard
iff the fixed 24-point chart occurs at some time in the following
sense. Rotate the coordinates by a quarter-turn multiple, then translate
them by a vector v. In those coordinates:

* The **initial** head is strictly west of x = −1 and north of y = 0.
  Both columns x = −1, 0 and the row y = 0 are initially white.
* At the observation, all 24 distinct absolute sites of `crown` in
  `SealCrown.lean` are black. Every other site on the three lines or
  in `SeedLive 0 (−2)` is white. The latter is the set x ≥ 0,
  j = x+y+2 in 0..10, x ≥ `seedStart j`. Fourteen of the 24 marks
  are live. Other colors off the inspected set are unrestricted.

This is exact agreement, not a test for any subset of 24 sites.
`crown_regular` gives late occurrences every 104 steps, with one
orientation and placement shift (−2,2) per block (hence physical drift
(2,−2) in the rotated frame). `crown_spacing` and `crown_times` fix
the rotation and exact elapsed time between **any** two occurrences
on the same orbit, even before that late regime.

`recognize f ps` tries four rotations and aligns (0,−1) with each
listed black point. It uses the initial finite state and a full true
list of current black sites (any order; duplicates harmless), not
the current pose or clock. `placements_iff` and `single` prove exact
search and uniqueness up to duplicate entries. `recognized` certifies
each positive on such an orbit. `identified` is the existential
equivalence; `flashes` gives one true residue per 104 sufficiently
late updates on a standard orbit, none on a nonstandard one. No
effective cutoff, finite negative test or universal convergence
is claimed.

## Replay

Lean 4.36.0. Provide the seven prebuilt seal modules `SealLines`,
`SealPose`, `SealTable`, `SealTrack`, `SealBadge`, `SealPhase`,
`SealRepeat` (in that dependency order) and their prerequisites on the
absolute colon-separated `prior_olean_paths`. The seven local sources
are in build order in the source-only manifest; the outer-frame
pulse modules are not needed. From this directory, using Bash:

```bash
set -euo pipefail
sha256sum -c CROWN.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < CROWN.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 31
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 31 printed audits used subsets of `propext`, `Classical.choice`,
`Quot.sound`. The retrospective checks in `SealCrown` are ordinary kernel
reductions. No numerical span-fourteen table or native oracle is used.

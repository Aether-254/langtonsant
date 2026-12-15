# Exact first-read horizon in a box centered at the initial head

Import `Pocket104`, namespace `LangtonsAnt.Pigment.Pocket`. Every
initial black cell is within Chebyshev distance R of the starting
head: both coordinate differences are at most R in absolute value.
There is **no further restriction on the number or arrangement** of
the black cells. The task is to decide whether the ant translates
by a fixed vector every 104 steps starting **at step zero**.

For **every integer R ≥ 0**, `physical_cutoff` gives the sharp
minimum length `budget R` of the read prefix:

* R ≤ 2: **zero**. No such immediate translation is possible
  (`no_motion`).
* R = 3, 4, 5, 6: **131, 214, 307, 393** reads, respectively.
* Even R ≥ 7: **52R + 81** reads.
* Odd R ≥ 7: **52R + 71** reads.

The supplied bound R need not be tight. For fixed R the executable
`screen R` needs only the successive read colors
(`physical_screen`). Even supplying the exact initial black count,
head and heading does not improve the threshold. The initial
black-site list itself is not supplied to this observer.

A length n observation comprises read indices 0,…,n−1. For every
R ≥ 3, `physical_pair` gives two starts with the same exact count (between
12 and 23), both in the box. Their positions and headings agree
through step n−1, and the reads agree through index n−2. They first
differ **at index n−1** for the threshold n above. Exactly one has
the stated translation from time zero. This does **not** rule out a
standard highway later on the other orbit.

## Geometry

The `capacity` table gives the exact least box radius of a start
at each of the 104 phases: a smaller box misses mandatory ink, and
at the least radius the sparse realization fits. The classifier
filters the possible phases using this table before accepting any
read prefix. These constraints matter at small R, where the
worst-case phase at larger radii may be impossible.

For small boxes 16 corner bounds across the four radii cover
all affordable phases. A 17-entry overlap table handles sites
shared by consecutive blocks. Farther sites lie on the same 22
translated rays as in `SpanRay`. At R = 3, 4, 5, 6 the sharp
witnesses start respectively at offsets 85, 2, 13, 31 from
the phase-two reference. The critical white cell is a translate
of the same reference phase seven in each case. Add a black
cell there, or add one harmless black cell in the box outside
the entire live strip. The finite checks in `PocketData` use
`decide +kernel`; no external output is trusted.

## Replay

Lean 4.36.0. Prebuild `SpanRayFinal` and `Meter104` with all of their
dependencies. Only the final adapter imports `Meter104`.
Set `prior_olean_paths` to all dependency
directories as absolute colon-separated paths. The eight sources
are listed in build order in `POCKET.SHA256SUMS`. In Bash:

```bash
set -euo pipefail
sha256sum -c POCKET.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < POCKET.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 37
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 37 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

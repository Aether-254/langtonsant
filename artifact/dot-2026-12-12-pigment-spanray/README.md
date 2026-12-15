# Exact first-read horizon in a box centered at the initial head

Import `SpanRay104`, namespace `LangtonsAnt.Pigment.SpanRay`. Every
initial black cell is within Chebyshev distance R of the starting
head: both coordinate differences are at most R in absolute value.
There is **no further restriction on the number or arrangement** of
the black cells. The task is to decide whether the ant translates
by a fixed vector every 104 steps starting **at step zero**.

For integer **R ≥ 7**, `physical_cutoff` gives the sharp minimum
length of the read prefix:

* R even: **52R + 81** reads.
* R odd: **52R + 71** reads.

A length n observation comprises read indices 0,…,n−1. The
executable `screen` needs only these read colors and tests the
104 cyclic offsets of the certified stream (`physical_screen`).
Even supplying the exact initial black count, head and heading
does not improve the threshold. The black-site list itself is not
supplied to this observer.

`physical_pair` gives two starts with the same exact count (between
12 and 23), both in the box. Their positions and headings agree
through step n−1, and the reads agree through index n−2. They first
differ **at index n−1** for the threshold n above. Exactly one has
the stated translation from time zero. This does **not** rule out a
standard highway later on the other orbit.

## Geometry

At a reference phase all future queries lie in the remainder of its
104-step block and the next live strip. For far cells the 11 weight
levels and the two x parities give 22 rays. Advancing by (2,−2)
on one ray costs 104 more steps. Seven corners dominate the possible
start poses, reducing the deadline proof to two parity inequalities
per corner and ray. Near queries cost at most 416 reads. Two
particular rays attain the odd and even deadlines, respectively at
offsets 46 and 31 from the phase-two reference. The finite checks in
`SpanRayData` use `decide +kernel`; no external output is trusted.

## Replay

Lean 4.36.0. Prebuild external imports `FuseContact`, `DialRecover`,
`MeterDecide` and `Meter104` with their dependencies. Only the last
adapter imports `Meter104`. Set `prior_olean_paths` to all dependency
directories as absolute colon-separated paths. The eight sources
are listed in build order in `SPANRAY.SHA256SUMS`. In Bash:

```bash
set -euo pipefail
sha256sum -c SPANRAY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SPANRAY.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 36
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 36 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

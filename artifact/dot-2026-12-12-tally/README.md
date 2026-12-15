# Exactly how long to observe: joint radius and ink caps

Import `Tally104`, namespace `LangtonsAnt.Pigment.Tally`.
The starting black cells form a finite set of at most **C** points,
all within Chebyshev distance **R** of the initial head. Neither the
actual support nor its exact radius is given. In the observation
problems the input list representing this set has no duplicates.
The target `Meter.Moving` is translation of **position and heading**
every 104 steps **from time zero**, not eventual onset.

## Optimal length

`colors R C n` gives the same sharp threshold for three observers:

* the n read colors, at indices 0 through n−1;
* n moves (n+1 positions, from time 0 to n) and the initial heading;
* all of the above, **plus** the exact initial black count.

The optimal n is `toll R C`:

* 0 if R ≤ 2 or C ≤ 10 (no positive inputs);
* for C = 11: 80 at R = 3, 96 at R ≥ 4;
* for C ≥ 12 and R ≥ 3: **52R + d**, with d given below.

| Radius | C=12 | C=13 | C=14–15 | C=16 | C=17–19 | C≥20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | −41 | −41 | −25 | −25 | −25 | −25 |
| 4 | −4 | 1 | 6 | 6 | 6 | 6 |
| 5 | −41 | 47 | 47 | 47 | 47 | 47 |
| even ≥ 6 | −4 | 1 | 6 | 21 | 81 | 81 |
| odd ≥ 7 | −41 | 47 | 47 | 47 | 47 | 71 |

With only the n+1 positions and **unknown** incoming heading,
`motions` gives exactly the same optimal length when possible:
R ≤ 3, or R = 4 and C ≤ 16, or R = 5 and C ≤ 14, or R ≥ 6 and
C ≤ 13. Outside this region even revealing the exact initial count
does not suffice at any length (see also `Parallax104` for the
infinite-path obstruction).

The functions `screen`, `motion`, `positions` are executable;
`solve`, `solve_oriented`, `solve_motion` prove their specifications.
For n = `toll R C` > 0, `last` gives two starts of the same count
and initial pose. They have matching positions and headings up to
time n−1 inclusive, and matching reads up to n−2. Their first read
disagreement is at index n−1. Exactly one translates from time zero.

## Proof and replay

Filter the 104 canonical phases by minimum support count and radius.
With a spare site, the maximum possible first contact is bounded on
22 translated rays; each phase is priced at the smallest allowed
radius and first cap with slack. At a saturated count it suffices to
confirm the required marks. For sharpness, 45 base examples at radii
3–7 and caps 12–20 extend by one 104-step block for each two units
of radius from radius six onward. The eleven-mark case has separate
witnesses. `TallyData` proves all finite ingredients by kernel
reduction.

Lean 4.36.0. Prebuild `ParallaxData` and `Meter104` with all of
their dependencies. Only the final adapter imports `Meter104`.
Give absolute dependency directories in `prior_olean_paths`.
The 15 sources are in build order in `TALLY.SHA256SUMS`.

```bash
set -euo pipefail
sha256sum -c TALLY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TALLY.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 53
test "$(grep -c 'does not depend on any axioms' "$out/audit.log")" = 1
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

One report (`tiny`) is axiom-free. The other 53 use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

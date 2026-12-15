# One bit of the limiting highway phase costs C revisions

Import `BeaconVerified`, namespace `LangtonsAnt.Pigment.Beacon`.
A phase anchor is a time t with `StandardHighwayFrom s t v`. In
particular, for all j ≥ 0 the read at t+j is the project's
`standardColor j`. The phase label is **t mod 104**. It does **not**
refer to the earliest time that an arbitrary cyclic translation starts,
or to the phase seen by a detector on a later shifted snapshot.
All phase anchors agree modulo 104 (`congruent`), so the question
**is t divisible by 8?** is unambiguous (`bit_iff`).

## Minimax result

At stage n a learner sees only reads 0 through n−1. It must converge
to the correct answer; it need not know when convergence has occurred.
A scored change at i compares stages i and i+1 for i ≥ K, where K is
any fixed cutoff. Even under all of these promises:

* exactly C distinct initially black sites, **all on**
  y=x+26 with x even;
* initial pose (0,0), north;
* eventual standard tail with known drift (-2,-2),

the least worst-case number of scored changes is exactly **C** for
the one-bit question (`binary`) and for the whole label (`whole`).
The learner can be chosen separately for every C and K. The same
`answer` and `readout` attain the bound simultaneously (`optimal`).
Their change bounds hold on arbitrary finite inputs; their phase
interpretation requires eventual standardness.

## Why a single bit suffices

Using c actual coding markers and C−c permanent invisible markers,
the label is (16+28c) mod 104. Each delayed extra coding marker
toggles the bit. A hypothesis that has already stabilized on the old
input is forced to revise on a sufficiently delayed extension. The
construction ends on one fixed initial board. More generally,
`minimax` applies to any statistic distinguishing consecutive values
in this cycle.

For C ≥ 1, at every finite cut of the blank read stream both bit
values are still possible (`indecisive`). With C ≥ 25 at least
26 labels, all multiples of four below 104, remain possible at
every such cut (`twenty_six`). This does not exclude other labels.
Neither finite settling nor a negative decision is claimed.

## Replay

Lean 4.36.0. Prebuild `GuideLimit`, `EntranceChecker`, `RelayGap`
and `RelayScore`, including dependencies. Neither the full Guide
adapter nor the period-104 classification is required here.
The seven sources below are in build order.

```bash
set -euo pipefail
sha256sum -c BEACON.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BEACON.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 27
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 27 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.


# Position observations and the missing first heading

Import `Compass104`, namespace `LangtonsAnt.Pigment.Compass`.
The target is physical translation of **both position and heading**
every 104 steps beginning **at time zero**. It is not the eventual
highway problem. All initial black cells are in the Chebyshev box of
radius R around the initial head. A length n **motion** observation
records n+1 positions at times 0,…,n.

* With the first heading supplied, `known_moves` requires and
  suffices with exactly `Pocket.budget R` moves: zero for R ≤ 2,
  then 131, 214, 307, 393 at radii 3,…,6; for R ≥ 7 the number is
  52R+81 at even R and 52R+71 at odd R.
* Without the first heading, `position_moves` and `all_positions`
  give the full dichotomy. At R ≤ 2 no positive start exists. At
  R = 3 the minimum remains **131 moves** (132 positions). For
  every R ≥ 4 even the **entire infinite sequence of positions**
  does not suffice. The same holds with the exact initial number
  of black sites supplied.
* `screen_known` and `screen_blind` are correctness statements
  for explicit list tests when observation is possible.
  `indistinguishable` gives two starts with exactly 17 black
  cells each in the radius-four box, opposite initial headings,
  opposite initial read colors and all positions equal. Both
  positions translate from time zero; all headings and reads agree
  from time one. Exactly one start translates in the full sense from
  time zero. **Both translate in the full sense from time one.**

## Proof mechanism

`trace_iff` characterizes equality of infinite paths on arbitrary
boards: same initial position, same first outgoing direction, and
equal initial colors at all positive-time visited cells. Any return
therefore fixes the incoming heading (`TraceEq.heading`).
`PositionFrom.pose` and `exact_pose` separate position translation
from full translation for **any** period and drift.

All twelve radius-three phases return by time 76. Their first
returning turn recovers the initial color because the starting
mark has flipped exactly once. At radius four, offset 68 has no
return: the start is outside the exact tail zone. Swapping its
color and reversing its initial heading leaves the first outgoing
direction fixed. A harmless off-path site equalizes the counts.
The finite comparisons use `decide +kernel` in `CompassData`.

## Replay

Lean 4.36.0. Prebuild `LangtonsAnt`, `PocketFit`, `PocketPairs`,
`PocketData` and `Meter104` with their dependencies. Only the
final adapter imports `Meter104`. Provide absolute dependency
directories in `prior_olean_paths`; the source manifest is in
build order.

```bash
set -euo pipefail
sha256sum -c COMPASS.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < COMPASS.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 49
test "$(grep -c 'does not depend on any axioms' "$out/audit.log")" = 1
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

There are 50 reports. One (`TraceEq.translated`) uses no axioms;
the remaining 49 use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

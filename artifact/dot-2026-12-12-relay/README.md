# Exact mind-change complexity of a standard entrance

Import `RelayVerified`, namespace `LangtonsAnt.Pigment.Relay`.
Input boards have **exactly C** distinct initial black cells, start
at (0,0) facing north, and are **promised to become standard**.
A deterministic learner reports a natural number after every finite
color prefix, including the empty one. Parameters C and K can be
known when choosing the learner. A scored change at i compares
answers after i and i+1 colors, for i ≥ K. The cutoff K is arbitrary
but fixed before play.

* The least possible worst-case number of scored changes is **C**.
  This holds for learning the earliest entrance to a translating
  pose clock (`sharp`) and even for learning **any** valid start
  for a 104-step clock, not necessarily the first
  (`even_nonminimal`). Correctness means eventual stabilization
  to such a number on every input; it does not require a verdict
  about when that has happened.
* The same estimator `predict` attains the bound for all C and K
  (`optimal`). It is the first component of `Guide.promised`.
  Guide's upper bound extends to any positive-clock input, but the
  matching lower bound here only needs standard inputs.
* `adversary` supplies one **fixed** initial board and a finite
  horizon by which all C changes have occurred. Every one of its
  initial marks lies on the Tiles half-ray and has been visited by
  that horizon. Intermediate comparison boards may contain unseen
  padding off that ray. Learners must work on the whole promised
  input class, not only on the final witnesses.
* For C > 0, `unavailable` is stronger than lack of a uniform
  deadline: on the complete blank read stream, **no finite prefix**
  certifies any entrance time bound. For every prefix length K and
  proposed bound J, there is another exact-C standard input agreeing
  that long but with no translating clock of any positive period by J.

## Construction

Add a selected tile sufficiently far in the future to leave every
prediction through a chosen cut unchanged. Its marker must be read
eventually, so the complete tape cannot stay identical. If two
104-clocks start by t, agreement on the first t+104 colors forces
them to agree forever. Hence waiting past the previous learner's
settled answer plus 104 before allowing the new marker makes the
previous answer wrong. Unqueried marks beyond the entire orbit keep
all auxiliary inputs at the advertised exact count. This is an
existence proof for a static initial input, not an online change of
the physical board.

## Replay

Lean 4.36.0. Prebuild Tiles through `TilesSync` and `TilesData`,
and Guide through `GuideVerified`, including dependencies.
The eight sources below are in build order.

```bash
set -euo pipefail
sha256sum -c RELAY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < RELAY.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 26
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 26 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.


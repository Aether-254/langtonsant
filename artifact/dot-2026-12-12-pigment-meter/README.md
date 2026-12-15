# 96 or 100 reads? Two sharp horizons

Import `Meter104`; namespace `LangtonsAnt.Pigment.Meter`.
Here `Moving s` means that **from step zero** the pose translates
by some fixed vector every 104 steps. All observations start at
step zero. The tests concern the standard 104-word and finite
initial black sets. The ant's initial list of black sites is
**not** supplied to the read observer.

## The optimal prefix classifier

`physical_cutoff` gives the exact answer at an initial population
cap of c black sites and an observation of the first n read colors:

* c ≤ 10: the answer is always negative, even at n = 0.
* c = 11: classification is possible **iff n ≥ 96**.
* c ≥ 12: there is no finite uniform observation horizon.

The criterion applies both to observing the colors alone and to
also observing the true initial count, head and heading. With
c = 11 the executable `screen` accepts precisely two possible
motifs (`physical_screen`); `physical_allowed` needs 80 colors at
offset 12 or 96 at offset 83. The offsets are measured from the
east-facing reference at certified phase two.

The lower-bound pairs `eleven_twins` and `twelve_twins` each have
the same initial head, heading and exact black count (11 or 12).
They agree for 95 steps or any prescribed number of steps,
respectively, yet exactly one start has immediate translation
(`physical_twins`). The recorded poses agree through the last
step of the prefix (`Twins.motion`).

## The arbitrary-phase implication

If a positive test must accept **every** length-n segment of the
cyclic certified word, even at the other offsets, then for c = 11
the exact threshold is **100**, not 96 (`physical_segment`).
`ninety_nine` matches offset 78 from 11 black sites but does not
give an immediate cyclic stream. The 100-step condition forces
infinite agreement at the matching phase (`full`). The existence
of some finite forcing length is equivalent to c ≤ 11
(`physical_finite`).

A backward schedule records the initial black sites forced by
first visits before each deadline. `incurs` constructs a realizing
seed, and `Window.lower` gives the matching lower bound for every
orientation. `MeterCheck` and `MeterFees` evaluate only finite
entries, via `decide +kernel`. At larger population a single distant
extra black site can be placed inside or outside the future query
set without affecting the entire prescribed finite prefix.

**Scope.** None of these lower bounds says the other orbit never
enters a highway after a transient. The failure is of *immediate*
agreement. No claim is made about deciding eventual standardness.

## Replay

Lean 4.36.0. Prebuild the `Fuse104` packet and its dependencies.
Only `Meter104` imports its final period-classification adapter;
the other external imports are `FuseTrace`, `FuseImmediate` and
`FuseExtremal`. Set `prior_olean_paths` to their absolute paths and
those of their dependencies, colon separated. The ten sources
are in build order in `METER.SHA256SUMS`. In Bash:

```bash
set -euo pipefail
sha256sum -c METER.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < METER.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 47
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 47 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

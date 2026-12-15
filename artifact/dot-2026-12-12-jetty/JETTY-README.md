# JETTY: four is sharp for staying in the closed forward half-plane

Import `JettySharp`, namespace `LangtonsAnt.Pigment.Jetty`.
`Ahead s m` concerns **m query positions, indices 0 through m−1**.
The half-plane is fixed by the initial position and incoming heading:
for a launch at (0,0) heading east, the requirement is x≥0.

## Results

* `horizon c m`: some finite launch of initial ink ≤c stays ahead for m
  observations iff c≥`price m`. The price is 0 through m=2, 1 for
  m=3..38, 2 for m=39..106, 3 for m=107..918, and 4 thereafter.
* `unlimited` and `highway`: four is the sharp minimum for staying in
  this half-plane forever. The minimum is unchanged when additionally
  requiring an eventual standard highway. KEEL gives the upper bound.
  A highway is not assumed for the lower bound.
* The four subcritical deadlines are strict: `zero`, `one`, `two` and
  `last`. At budgets 0, 1, 2 and 3 every such trajectory crosses the
  line by index 2, 38, 106 and 918 respectively. For each deadline n,
  an example stays ahead for indices 0..n−1 and first reaches x=−1
  at index n. Concrete examples use successive initial segments of
  [(0,−1),(2,1),(3,3)] with head (0,0) pointing east.
* The universal bound allows infinite boards. Only the initially black
  sites actually queried, on the forward side, at indices 0..n−1 need
  to be covered by a list of the given length. Thus `early`: if the
  first 919 positions remain ahead, at least four distinct initially
  black sites have been queried among the first 918 observations.
  No restriction on any other ink is needed.

This is not a minimum for arbitrary distant modifications. A construction
that returns behind the initial boundary may make use of prior ink.

## Verification

The finite search stores known positions and current colors as natural
number masks. When a new black site is selected it is removed from the
remaining budget. Repeated encounters are forced. Running out of fuel
without reaching x=−1, or leaving the computational grid by another
edge, fails the checker. A branch may reuse a theorem only by matching
every field of its indexed ticket; the ticket choices are untrusted.
A separate direct replay certifies the positive trajectories.

Lean 4.36.0. Prebuild `LangtonsAnt`, `FiniteAnt`, `DockPhase`, `KeelBoot`
and their dependencies. `JettyBound` does not require KEEL. The manifest
is in build order. All 36 audit reports use only standard axioms.
No width-fourteen table is required.

```bash
set -euo pipefail
sha256sum -c JETTY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < JETTY.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 36
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

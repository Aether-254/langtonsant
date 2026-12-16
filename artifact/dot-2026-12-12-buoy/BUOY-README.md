# BUOY: active additions and exact ranks among standard streams

Import `BuoyExact`, namespace `LangtonsAnt.Pigment.Buoy`. Use the
full binary read tape and its prefix topology. Standard means that
from some time the reads are precisely the project's `standardColor`
word. For physical states this agrees with `EventuallyStandard`.
The construction **starts** with an eventually standard orbit; it
does not prove every finite board is eventually standard.

## Physical extension

* `distant`: given a finite input f already known to be eventually
  standard, arbitrary N,R,c, append **exactly c** distinct new marks
  outside the origin-centred closed Chebyshev ball of radius R.
  The initial pose and reads 0,…,N−1 are unchanged. Each added
  mark is queried and the resulting orbit is eventually standard.
  No old mark is moved or erased. In particular c=1 is allowed.
* `all_scripts`: one original highway entry time T≥N, frame r,o
  and lead bound suffice for all finite Boolean scripts. In local
  coordinates prepend k quiet tiles, with k at least
  ‖o‖∞ + R + radius(f) + T, where the radius includes the initial
  head. A quiet tile moves by (−2,−2) in 104 steps and uses no mark;
  a loud tile uses one mark and moves by (−8,−8) in 548 steps.
  All marks are installed **initially**. For script length m and
  c loud tiles, the same orientation re-enters at
  U = T + 104(k+m) + 444c, after a local displacement of
  (−2(k+m)−6c, −2(k+m)−6c). Every added mark has a query between
  T and U−440 inclusive. These are supplied anchors, not claims
  of earliest onset.
* `raise`: every prefix of a standard stream of minimum price d
  has a standard continuation of minimum price d+c for every c.
  Its supplied anchor U satisfies U ≡ T+28c mod 104. Choose the
  original entry after seeing all d active initial sites. This and
  coverage of the new marks give a lower bound for **every**
  realization of the full new stream, not just the constructed one.

## Relative and ambient derivatives

Write S(A) for the standard members of A. `Cap C` allows at most C
initial black sites with arbitrary pose, `Minimal C` means minimum
such cost exactly C, and `Exact C` means some presentation with C
distinct sites, normalized to (0,0), north. The latter need not have
minimum C. All neighborhoods require exact agreement on a finite
read prefix.

* In the **standard subspace**, one derivative sends S(Cap(C+1))
  to S(Cap C) (`step_cap`). The relative iteration `layer`
  starts by retaining only standard tapes and filters again at
  each derivative. Thus `layers` sends budget C+k to C in k steps.
  For standard minimum d, membership at stage k is equivalent to
  d+k ≤ C (`relative_iff`), and the rank in budget C≥d is C−d.
  `locked` supplies an isolating prefix of price d even against
  **all** competitors of budget d.
* In the **ambient binary shift**, derive without requiring
  membership or standardness. `ambient` gives the same identity
  after retaining only standard points at the end. The same
  membership and isolation assertions hold for standard points
  (`ambient_iff`, `ambient_rank`). `height`: stage C is nonempty
  (the blank tape survives) and stage C+1 is empty.
* `closures`, `equal_after`: S(Minimal C), S(Exact C) and
  S(Cap C) have identical ambient closures and identical ambient
  derivatives of every positive order. This does **not** assert
  that their limits in the full shift are all standard.

## Replay

Lean 4.36.0. Prebuild `TilesCoincide`, `TilesData`,
`PaletteRadius` and `DockOutcome` with transitive dependencies.
The six files are listed in build order. All 34 reports use only
the three usual axioms or subsets thereof. No new numerical search
or width-fourteen table is required.

```bash
set -euo pipefail
sha256sum -c BUOY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BUOY.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 34
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

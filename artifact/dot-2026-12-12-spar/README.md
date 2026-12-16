# SPAR: compulsory successor gaps and unconditional diagonal speed 1/12

Import `SparPair` for the local results (namespace
`LangtonsAnt.Pigment.Spar`), `SparFront` for rates
(`LangtonsAnt.Pigment.SparRate`). This packet makes no receiver
or edit assumption.

## Two consecutive gaps

Fix a finite f and a quarter-turn chart r, writing L for the sum
of the two coordinates in that chart. A `Tack.High` at t means
the first hit of Lₜ, heading east, where Lₜ>2·radius(f)+3 and the
initial sup radius includes the head. For first east records at
levels Lₜ, Lₜ+2, Lₜ+4 at t,u,v in this same chart, let k=u−t.
The three records are premises, not promised future visits.

* `thirty`: k<24 implies v−u≥30.
* `gap`: k=10 implies v−u≥38.
* `pair`: k<24 implies v−t≥48 and v−u≥30.

MAST's eight-step earlier-pivot credit and horizontal clock
reduce the candidate successor 28 to its central pivot. A black
approach would repeat a site already touched by the sweep at
index 16, impossible by the fresh two/five split. But the required
white is still black at the critical time. In the 10-gap case
TERN already gives 34. Two more cases use the retreat through
step 28, its carried board colors and the remote inequalities.
At 34 an outer pivot needs a forbidden pair of whites; at 36 the
central pivot either has a black approach or another forbidden
white pair. These exclusions are symbolic, not a trajectory scan.
No assertion of attainability at 30, 38 or 48 is made.

## Arbitrary later visits, not necessarily records

`terminal` and `account` pay 24 per two levels on a train of
first east records. Pairing is non-overlapping: a deficit from
one short gap is paid by the next gap, leaving only a possible
terminal debt from k=10,18,20,22. For n level pairs from t to u,
`steps` gives t+24n≤u+14. From a single high first east record t,
for any v≥t and y=Lᵥ−Lₜ, `window` gives

    12·y ≤ v−t + (14 if y is even, 3 if y is odd).

`frontier` instead assumes H>2·radius(f)+3 and **all** visits
before t strictly below H. Then 12·(Lᵥ−H)≤v−t+C with C=14 for
kinetic alignment (H+1)%2=axisParity(chart f.toState r), else
C=25. The sharper SKEG corrections under receiver exclusion
remain separate; this estimate holds without that assumption.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MastPivot`, `TernPair`,
`MastWindow`, `SkateBounds`, `FinFront` and transitive imports.
Fifteen modules in manifest order; forty strict axiom reports
use only ordinary axioms.

```bash
set -euo pipefail
sha256sum -c SPAR.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SPAR.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 40
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

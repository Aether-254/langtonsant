# BIGHT: a conditional, two-mark attachment

Namespace `LangtonsAnt.Pigment.Bight`. This works on the **initial**
board with the old starting pose, not by changing the board mid-run.

## Local receipt

In coordinates given by `normalize r o` (a quarter-turn and translation),
suppose the unedited head first reaches the line x+y=0 at time t, at the
origin facing east. All previous positions have x+y<0. Let
`H = level r o`, the global diagonal height in this rotation. Require
`2 * Palette.radius f < H`, so the whole closed forward half-plane
was initially white. At **time t, before its read**, require:

* white: (0,−1), (−1,−1);
* black: (−1,0), (−2,0), (−2,−1).

These are `Edge` with its separate freshness bound. Add exactly (1,0)
and (1,2), in this chart, to the initial black list. They are new
and distinct. The bound `2R ≤ H` puts both strictly outside the
origin-centred sup-norm radius R.

## Effect

`Edge.actual` transfers the same pre-read colors (and white origin)
to the edited run. `Edge.same` and `Edge.missed` prove agreement on all
reads at indices < t+8 and no query of either addition before t+8.
The eight reads use only the origin and the five sites above. At t+8
the head is back at the origin facing east on black, and **every**
bit in x+y≥0 agrees with KITE (`Edge.charge`). No later read can
escape that half-plane (`Charged.stays`). The edited run queries the
two marks at t+11 and t+47, has a translating 104-clock from t+298
and a standard anchor at t+400 (`Edge.flight`); no earliest-onset
claim. `Edge.install` gives `Dock.Extension` for every N ≤ t+8.

`Cofinal.direct` assumes such receipts at unbounded H on the original
trajectory, allowing the rotation to vary. It gives two arbitrarily
distant, active additions preserving any chosen finite read prefix.
`Cofinal.crest` additionally assumes `Quay.Live` (duplicate-free and
all initial marks active). Conversely, failure of direct two-mark
extension rules out all sufficiently high receipts (`obstructed`).

Cofinality is **not** proved. There is no universal two-mark bound here.
This does not contradict PLANE: the return uses pre-existing ink
behind the line before entering the protected half-plane.

## Replay

Lean 4.36.0. Prebuild `KiteData`, `BuoyChart` and `QuayOne` with
their transitive dependencies. Five sources in manifest order;
37 reports use only subsets of `propext`, `Classical.choice`,
`Quot.sound`. No width-fourteen table required.

```bash
set -euo pipefail
sha256sum -c BIGHT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < BIGHT.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 37
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

# Learning a translating clock from observations alone

Import `GuideVerified`, namespace `LangtonsAnt.Pigment.Guide`.
At stage n the input is exactly the n colors read so far, including
the empty word at stage zero. The programs receive **no** pose,
initial black count C, radius, period bound or onset bound.
Theorems apply to arbitrary finite starting boards. A change at i
means distinct answers after i and i+1 colors.

* `estimate` stabilizes after at most **2C+1 changes**. Its limiting
  value is `some (t,p)` precisely when t is the earliest entrance to
  a positive translating clock and p the least positive period,
  minimized over **all** possible start times. Equivalently, there
  exists a shift v with `Oblique.Clock.Fundamental s t p v`
  (`all_inputs`, `physical`). The limit is `none` precisely when
  there is no positive translating clock (`absent`).
* `verdict` reports whether the current estimated period is 104.
  The answer stabilizes to eventual standardness, with the same
  **2C+1** change bound (`standard`). The finite-support period-104
  classification is used only to justify this interpretation.
* Under the promise that **some** translating clock exists,
  `promised` learns the same pair with at most **C changes**
  (`has_clock`). It starts at the certified blank-board pair
  (9977,104) and retains its most recent positive answer.
  It is not required to identify nonexistence.

These are **limit** results. There is no asserted bound on the time
of the last change. An answer need not yet be right for the real
board, even when it has remained unchanged for a long time. In
particular neither `none` nor a current candidate is an irrevocable
certificate for the unknown initial board.

## Mechanism

At each length n, reconstruct the north-facing minimal board
realizing the supplied prefix. The state changes exactly on a
Scribe prediction error, so at most C times. Once stable it has the
entire input's read stream, though it need not contain invisible
initial marks. Search the current model for the least p in 1 through
n translating at n, then for the least start t in 0 through n for p.
This tests actual clocks of the model with `Ledger.fixed`, not just
repetition of the sample. The canonical clock theorem ensures both
minima occur together and a valid pair cannot change on an unchanged
model. The estimates are computable, with no efficiency claim.

## Replay

Lean 4.36.0. Prebuild `ScribeMinimax`, `CanonicalClock`, `BlankClock`,
`LedgerCheck` and `Period104Verified` including dependencies.
The nine sources below are in build order.

```bash
set -euo pipefail
sha256sum -c GUIDE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < GUIDE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 41
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
test "$(grep -c 'does not depend on any axioms' "$out/audit.log")" = 1
```

All 42 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.


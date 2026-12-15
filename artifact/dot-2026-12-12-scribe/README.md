# Online color prediction with an unknown initial board

Import `ScribeMinimax`, namespace `LangtonsAnt.Pigment.Scribe`.
There is no bound on the positions of initially black sites.

Before each read at index i, the fixed predictor `guess` is given
only the i previous colors. It reconstructs their minimal realization
and simulates the next read. On any trajectory it errs **exactly**
at first visits to initially black sites (`error`). Thus the cost d
of an observed n-bit prefix is the number of different initially
black sites queried by indices 0 through n−1. It is computable from
the tape alone: d = `(Ledger.model xs).black.length` (`realized`).
It is the minimum number of initial marks needed for that history.

## Pointwise minimax theorem

Fix an n-bit history with d ≤ C. The score counts mistakes at
indices K through k−1 for any finite k ≥ K, where K ≥ n is any
**fixed** scoring start. Predictions can still adapt to all observed
bits, including the unscored intervening bits. The worst-case
remaining mistake budget is **C − d**. In particular, from the
empty history the exact answer is C, however late scoring starts.

* `TapeOnly`: upper bound for every realization with at most C
  initial marks, all poses allowed. One read-only rule attains it
  without knowing C, pose, history length or scoring start.
* `Uniform`: matching lower bound even with the exact total C and
  the starting pose disclosed. `Causal` allows arbitrary deterministic
  use of the known starting pose, the past reads and hence all past
  movements. The rule can be chosen separately for each history, C
  and K. `reset_late` produces a **single finite initial board** of
  exactly C marks and a finite scoring endpoint k witnessing the
  bound. It does not change the board during play.

The lower bound chooses a delayed binary split at each step, using
escape from finite sets. The two continuations agree up to their
first differing color, and one must give an error. Remaining marks
can always be placed beyond the resulting finite test.

These are bounds on prediction errors, **not** on their last time or
onset of a translating clock. The scoring endpoint witnessing the
lower bound can depend on the predictor.

## Replay

Lean 4.36.0. Prebuild Ledger through `LedgerConfirm` and
`LedgerActive`, including dependencies. This packet does not need
`LedgerCheck` or ChordDecision. Supply absolute dependency paths in
`prior_olean_paths`. All six sources are in build order.

```bash
set -euo pipefail
sha256sum -c SCRIBE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SCRIBE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 23
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 23 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

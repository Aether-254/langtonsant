# Counting color prefixes with a bounded initial black set

Import `GlossAfter`, namespace `LangtonsAnt.Pigment.Gloss`.
The observed word consists of reads 0 through n−1. The initial head
coordinate, heading and black sites are unrestricted. Only the number
of initially black cells has a cap C. There is no support-radius or
eventual behavior hypothesis.

* `dictionary n C` computes all and only the attainable n-bit words,
  with no duplication (`unique`). The answer is the same with at most
  C cells and arbitrary pose (`at_most`) as with **exactly** C distinct
  cells at pose (0,0), north (`exact_count`).
* Its length is bounded by `volume n C` (`ceiling`), the truncated
  Pascal sum with recurrence V(n+1,C+1)=V(n,C+1)+V(n,C), both axes
  set to one. In particular it is at most **(n+1)^C** (`polynomial`).
  This is a polynomial bound for fixed C, not uniformly in C.
  The count concerns the full read colors, not just expansion events.
* After any history xs, `after_ xs k C` computes all distinct extensions
  by the next k reads (`extension`, `distinct_after`). Its size is at
  most V(k,C−d), hence at most **(k+1)^(C−d)**, for d=`cost xs`
  (`budget`, `degree`). On physical input d counts the initially
  black sites already queried. The result is empty if the history
  is inconsistent with the cap. The k bits start *immediately*
  after xs; unobserved time gaps are not included in this claim.

The algorithm branches on deviations from Scribe's deterministic
prediction, counting the exception patterns exactly (`length`).
The Pascal sum counts candidate strings, **not** necessarily feasible
ones. Each candidate is filtered by direct replay on its reconstructed
minimal board. Neither the size bound nor the enumeration implies a
bound on the last error or a clock-onset decision.

## Replay

Lean 4.36.0. Prebuild Scribe through `ScribeMinimax` including
dependencies. All five sources are in build order.

```bash
set -euo pipefail
sha256sum -c GLOSS.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < GLOSS.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 20
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 20 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.


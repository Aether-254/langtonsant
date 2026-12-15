# Clipped grammar bounds and unbounded initial mark budgets

Import `FraySpike`, namespace `LangtonsAnt.Pigment.Wicker.Fray`.
Soundness means **every** generated word is an actual finite read word.
A factor is any contiguous substring, including a prefix or suffix.
Time M refers to M reads, at times 0 through M−1.

## Factors of a sound grammar

* `sparse`: for a sound grammar of charge c = 2 + Σ(1+|RHS|), among
  the 2^n payloads of WICKER, at most c · (144n+33)^2 · 65536 distinct
  inputs have their woven word as a factor of **any** generated word.
  The surrounding words need not have a common length or context.
* `missing`: at n = 3(c · 465² · 65536 + 1) a physical word w of
  length N = 144n+32 never occurs even as a factor. It queries N
  distinct sites, N/2 of them initially black. Thus
  `factor_obstruction` and `prefix_obstruction` exclude every sound
  context-free language containing all such words as factors or
  prefixes. `roadblock` gives one fixed origin/north board with N/2
  black cells whose every prefix of length at least N is missed.
* `forever`: the same w witnesses failure at every horizon M ≥ N
  with any exact mark count at least N/2, using boards which may
  depend on the horizon and count.

The parse is clipped to the visible factor *before* selecting a
balanced interval. At each node two counters i,j record visible
letters strictly outside its parse to the left and right. Hidden
slack at a boundary is allowed precisely when its counter is zero.
The selected interval of width d and offset l has counters l and
N−l−d, determined by the old certificate; no hidden lengths enter
the count. Both exchanges preserve the visible length. Hidden lengths
may change: the use of global grammatical soundness is essential.

## Sparse spikes in the allowed initial count

Let C be any function from word length to the natural numbers.
`Unbounded C` means ∀k ∃M, C(M) ≥ k. No monotonicity, asymptotic rate
or bound on the gaps is imposed.

* `common` and `common_prefix` choose **one M ≥ N with C(M) ≥ N**
  before considering any length-N physical word. Every such word
  extends to M reads from an origin/north board with exactly C(M)
  distinct black sites. In `spike` the threshold is raised above
  C(i) each time an additional early index i must be excluded.
* `pad` retains all initially black cells of the least realization
  and gives it exactly the requested count. Every added mark is
  absent from the full first M queries of **both** boards
  (`Padded.hidden`), and `Padded.full_tape` proves equality of all
  M reads. No claim about time M or later is made.
* `not_contained` gives arbitrarily long words in this budgeted
  dictionary missed by any sound grammar. Thus `no_supply`,
  `no_exact` and `no_at_most` exclude context-freeness, respectively
  for the executable dictionary, exactly C(M) distinct marks at
  origin/north and at most C(M) list entries at any pose. There is
  **no** conclusion about one fixed finite budget.

## Replay

Lean 4.36.0. Prebuild `WickerCaps` including its dependencies
(`WickerParse`, `WickerPool`, `WickerSize`, `WickerRigid` are also
imported directly). The nine sources are in build order.
No numerical width-fourteen acceptance is needed.

```bash
set -euo pipefail
sha256sum -c FRAY.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < FRAY.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 44
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

Of 44 reports, `Piece.outer` uses no axioms. The other 43 use only
subsets of `propext`, `Classical.choice` and `Quot.sound`.

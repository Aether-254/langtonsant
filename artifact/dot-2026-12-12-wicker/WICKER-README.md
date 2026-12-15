# Exponential grammar charge for finite read words

Import `WickerCaps`, namespace `LangtonsAnt.Pigment.Wicker`. A binary
read word of length N records the initial N queries (times 0 through
N−1). A physical word may start from any board and pose. By
`Prism.tree_iff`, `Gloss.sound` and `Gloss.exact_count`, allowing infinite
boards here does not enlarge the language of finite words.

## Checked conclusions

* `noncontext` and `physical`: **the language of all finite physical read
  words is not context-free.** `sandwich` proves more: no context-free
  language lies between `SimpleHalf` and `Calyx.Real`. SimpleHalf
  consists of physical words with N distinct queried sites and N/2
  initially black queried sites. The sandwich permits arbitrary choices
  on all other physical words.
* `charged`: even at just **N = 144n+32**, a grammar accepting all
  SimpleHalf words and rejecting all impossible words at that length
  has charge c satisfying **2^n ≤ c · (N+1)^2 · 65536**.
  Here c = 2 + sum over productions of (1 + right-hand-side length),
  counting duplicates. `obstruction` gives a missed SimpleHalf word or
  a spurious word at n = 3(c · 465² · 65536 + 1), N as above.
* `charge_capped` gives the same lower bound if the grammar exactly
  recognizes the dictionary at that length with budget at least
  72n+16. By `Gloss.at_most` and `Gloss.exact_count`, the dictionary
  allows at most that budget at arbitrary pose, equivalently exactly
  that many distinct initial marks at the origin facing north.
  `half_budget` rules out a context-free dictionary with a length-
  dependent budget C satisfying k ≤ 2C(k) for every k. This is **not**
  a conclusion about one fixed constant budget.

## Why interval exchanges force an exponential bound

`Grammar.Derive` allows one nonterminal to be rewritten in any left
and right context by any production on a finite list. There is no
normal-form hypothesis: mixed, empty, unit, repeated or cyclic rules
are allowed. `Grammar.parse_iff` proves equivalence with the binary
recursive parse used in the proof. The labels are all suffixes of
right-hand sides or of the start phrase, charged with multiplicity
(`Grammar.label_count`).

Use the three LOOM arms with 6n addresses each. Each arm repeats the
same arbitrary n-bit payload six times; the middle visits addresses
in reverse order. Every diagonal payload is physical, collision-free
and exactly half black. `Grammar.balanced` selects a parse piece of
width w with H < w ≤ 2H for H = 48n+15. Its certificate records a
label, offset, width and the two eight-bit windows starting at the
two cuts (zero-padded at the end). This gives at most
c · (N+1)^2 · 2^16 certificates, with no alignment assumption.

For a shared certificate, either parse may receive the other's
piece. The boundary windows ensure that each eight-bit unit acts
as exchanged exactly when its start lies in the interval; this is
`transfer` and `exchange`. Physicality of both exchanged words
requires the two LOOM inequalities in both directions. At a differing
bit this forces identical selection flags in all three arms
(`both`). For every j<n, at least one start of address j+n or j+4n
is in the interval (`visible`); but the outer starts of the same
address are 96n+32 apart, greater than 2H. Thus no differing bit
is possible. The 2^n payloads require distinct certificates.

## Replay

Lean 4.36.0. Prebuild `LoomForm` and `LoomTriple` with their dependencies.
All fourteen sources are in build order. No width-fourteen table or
enumeration at the explicit obstruction length is needed.

```bash
set -euo pipefail
sha256sum -c WICKER.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < WICKER.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 58
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

Of 58 reports, `Grammar.tail_count` uses no axioms; the other 57 use
only subsets of `propext`, `Classical.choice` and `Quot.sound`.

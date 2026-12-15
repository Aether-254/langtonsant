# A Cantor-space code for all physical read streams

Namespace `LangtonsAnt.Pigment.Chronicle`. Import `ChronicleSharp`
for finite budgets and `ChronicleHorizon` for the executable inverse.
The streams here are complete one-sided binary sequences beginning at
the initial pose. A physical stream is the read tape of some initial
board, **possibly infinite**, with arbitrary pose.

## Initial colors in order of discovery

* Discovery i (starting at 0) is the (i+1)-st **distinct site** queried.
  Its bit is its initial color. Every i occurs exactly once at a first
  visit (`occurs`, `unique`), using escape from finite sets; this does
  not require permanent departure from any site.
* `expand` takes **any** binary discovery sequence. On a fresh site it
  consumes one input bit, and on a repeated query it emits the color
  forced by earlier reads. Every output is physically possible. The
  proof constructs a single realizing board as a union of visible
  prefix models (`realize`), not just a separate board at each horizon.
* The ambient space of binary streams uses the prefix topology.
  `homeomorphism`: expansion and `unpack` are mutually inverse and
  continuous between the full space and the physical read language.
  This is **not** a shift-conjugacy assertion. The physical language
  is closed and perfect. Both the streams admitting finite initial
  support and those admitting no finite realization are dense in it.
* `finite`, `minimum`: a read stream has a finite-support realization
  iff its discovery stream is eventually zero. Its least possible
  support size is exactly the total number of ones in that discovery
  stream. This is not a count of unseen black sites. The universal
  highway conjecture is equivalently restricted to expansions of
  eventually zero inputs (`exhaustive`); the equivalence does not
  establish the conjecture.

## Exact finite information

Let n be an observation count, including read indices 0 through n−1.
Let r = `size x n` count distinct sites for that physical history and
d = `price x n` count the initially black ones among them.

* `sync`, `recover_iff`, `emit_iff`: exactly r discovery bits are both
  necessary and sufficient to specify the n-bit read prefix.
  `scan x i n` returns the discovery bit iff i < r, otherwise none.
* With C≥d, the same finite discovery extensions work whether the
  total initial budget is at most C, exactly C distinct sites, or
  minimum cost C (all C exposed in the minimal realization).
  A k-bit candidate is possible iff it agrees with the observed
  discoveries through their overlap and contains at most C ones
  (`access`). The first k discoveries are therefore determined iff
  k≤r or d=C (`knows_iff`). This concerns **finite** extensions;
  no assertion that the different infinite languages are equal.
* `run_inverse` uses the executable `decoder D`. For discovery index i,
  the universal count D(i+1) = 2^(floor((i+25)/4)+1) suffices by
  BandEscape's 4·floor(log₂ n) ≤ r+25. D(0)=0. This upper bound is
  deliberately coarse. `minimumWait k` is the **least** uniform
  observation count determining k discoveries, computable by finite
  search through D(k) inclusive (`sharp`, `interval`). The search
  enumerates legal histories and is not a practical runtime estimate.
  Neither bound is a deadline for reaching a highway.

## Replay

Lean 4.36.0. Prebuild `StrataDensity`, `GuideSearch`, and `BandEscape`
including their dependencies. Only the last module needs BandEscape.
All twelve sources are in build order.

```bash
set -euo pipefail
sha256sum -c CHRONICLE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < CHRONICLE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 81
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 81 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.


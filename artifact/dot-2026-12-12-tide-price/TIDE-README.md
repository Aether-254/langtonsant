# TIDE: the cost of requiring a standard continuation

Import `TideUniform`, namespace `LangtonsAnt.Pigment.Tide`. These
thresholds are defined noncomputably by least existence. The total
definitions default to zero on empty feasible sets; all threshold
claims below include hypotheses ensuring their sets are nonempty.

## Prefix prices

Let x be a physical read stream, even from an infinite board, and
n the number of known reads (indices 0,…,n−1). Write p(n) for
`Strata.price x n`, the minimum number of initial black sites for
those reads. Write μ(n) for `mu x n`, the minimum when the
completion must also be standard. These depend only on the prefix.

* For any c, such a completion exists at budget c iff μ(n) ≤ c.
  Equivalently one can ask for an exact c-site realization, or for
  a **whole tape of minimum cost c** (`available`, `exact_count`,
  `minimal`). KITE gives existence at p(n)+3; BUOY gives upward
  closure at every reachable price. Thus p(n) ≤ μ(n) ≤ p(n)+3.
* Equality μ(n)=p(n) holds exactly when the forced canonical
  minimum prefix board is itself eventually standard (`free`).
* In the standard subspace, the k-th derivative of the standard
  budget-c prefix cylinder is nonempty iff μ(n)+k ≤ c
  (`relative`). The same test detects **standard members** after
  k ambient derivatives (`survival`); this need not decide whether
  nonstandard members survive there.

## Stabilization

μ(n) is nondecreasing. It is bounded iff x has some finite-board
realization; otherwise it tends to infinity. For a tape of minimum
price d, write M=`crest x`. Then both prices eventually stabilize:
p(n)=d and μ(n)=M. Precisely M is the least cap for which x lies
in the ambient closure of the standard cap family. Thus d≤M≤d+3,
and M=d iff x is standard. If there were a nonstandard finite-price
tape, M would be d+1, d+2 or d+3. Neither the existence of one nor
a finite bound for settling is asserted.

## Higher ambient derivatives

For positive order j let Uⱼ be the least c for which x occurs in
the j-th ambient derivative of the standard budget-c family.
The Lean index is zero-based: `need x i` means Uᵢ₊₁. For every
minimum-d tape this least budget is attained and all larger budgets
work (`member`, `threshold`). The formulas are

* U₁ = max(M,d+1);
* Uⱼ ≤ Uⱼ₊₁ ≤ Uⱼ+1;
* d+j ≤ Uⱼ ≤ U₁+j−1.

Consequently Uⱼ−(d+j) lies in 0,…,2, never increases and can
drop strictly at most twice. It is eventually constant
(`TideSlack`). This does not require all ambient limits to be
standard.

## Uniform forms and replay

For every w, the inequality μ(n)≤p(n)+w on all physical prefixes
is equivalent to M≤d+w on every finite-price tape. The case w=3
is proved. The case w=0 is equivalent to the highway conjecture;
w=1 is equivalent to the first **ambient** derivative of the
standard cap-(c+1) family being the whole cap-c family for every c.
Those two equivalences do not assert either condition.

Lean 4.36.0. Prebuild `BuoyExact` and `KitePrice` with transitive
dependencies. The five files are listed in build order. All 43
reports use only subsets of the three usual axioms.

```bash
set -euo pipefail
sha256sum -c TIDE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TIDE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 43
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

# DRAWLINE: causal cones from actual first discoveries

Namespace `LangtonsAnt.Foreland.Drawline`. Use any initial
state s, finite or infinite. Write p_j for the position at
time j. The N queries are at indices 0,…,N−1. The endpoint p_N
is observed but its initial color is **not** another source.

`active s N` gives either

    42‖p_N−p₀‖∞ ≤ N + 22C

or an index 0<k<N with

    42‖p_N−p_k‖∞ ≤ N−k + 22C,

where p_k was initially black in s and k is its **first**
query. Thus the later source is charged only the time
*remaining after discovery*, not the full horizon. Here
C=`Foreland.cost 42`, an explicit large universal constant.

At a cut 0≤i≤N, `history` offers either a site first visited
by i with time budget N−i, or a first discovery of an initially
black site at i<k<N with budget N−k. Both use the same additive
22C. For any later starting time one can take s to be the
state at that time; then “initially” and “first” refer to that
new start. No infinite-support restriction is needed.

## Argument

Choose a as the last query after the cut to an initially black
site, or i if none, allowing repeated contacts. FORELAND gives
some j≤a from which the endpoint is within (N−a+C)/42.
If j≤i the old-path alternative already works. Otherwise:

* If a−j<C, use the site at a directly. The alternating axes
  give 42‖p_a−p_j‖∞≤21(a−j+1)≤21C. The final jump costs
  N−a+C, giving exactly the displayed 22C allowance.
* If a−j≥C, recurse at the strictly earlier endpoint j.
  The earlier result already uses the full 22C, but the
  uncharged time a−j absorbs the extra C, once. This avoids
  accumulating a separate allowance for every recursive call.

Finally replace a repeated witness by its first occurrence.
The elapsed time available never decreases. This also handles
i=N, N=0, a=i and j=a. No completeness or optimality of the
cone estimate is claimed.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `ForelandContact`, `ForelandVerified` and their transitive imports on LEAN_PATH. Compile all 4 modules in manifest order. All 11 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c DRAWLINE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < DRAWLINE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 11
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

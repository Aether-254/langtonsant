# FORELAND: lifting an axis clock to new frontiers

Namespace `LangtonsAnt.Foreland`. This packet proves the
symbolic transfer. Its only speed premise is `EastClock`,
which has exactly the statement of the previously certified
`FreshPieces.Tenth.fresh_rate`: from any state starting west
of X with the whole half-plane x≥X white, 42(x_N−X)≤N+279.
See the separate adapter for that discharge. No finite-support,
strip, trajectory-periodicity or standardness premise is used.

Write p_j for the position before reading at time j. A mark
means a site **initially** black, not a later black read.
For arbitrary 0≤i≤N, take the set

    A = {p_j : 0≤j≤i} ∪ {p_j : 0≤j<N, initially black}.

The unedited path through i and initial marks queried up to
but **not including** N are the only elements required.

* `diagonal`: for any quarter-turn chart and either signed
  diagonal, if **every point of A** has chart level X+Y≤H,
  then **21·(X_N+Y_N−H) ≤ N−i+C₂₁**. The chart convention is
  the inverse rotation by the Direction r. H need not be
  reached. This holds for finite windows arbitrarily late
  on the same orbit, with the same universal allowance.
* `contact`: **some actual point q of A** satisfies
  **42·‖p_N−q‖∞ ≤ N−i+C₄₂**. This is not distance to the
  bounding box or convex hull of A. For i=0, `origin`
  yields the initial head or a queried initial mark as q.
* `crater` is the separation form, for any integer gap B
  from all of A in sup distance. `Scale.clock` is the more
  abstract height estimate.

The constants are uniform but very large; these are slope
results, not small numerical intercepts. Writing

    K(B) = 42·(floor((B+1)/2)+1) + 279,
    C₁ = 0,    Cₐ₊₁ = max(Cₐ, K(a·(Cₐ+a)))  for a≥1,

the actual Lean constants are `cost 21` and `cost 42`.
There is no hidden dependence on s, N, i, initial support,
or the selected function. The claim is not optimality.

## Why a rectangular estimate suffices here

1. `Early s N B` means every query before N to an **initial**
   black site occurs by B. The sup displacement at time t is
   at most floor((t+1)/2), by the two alternating axes.
   Crop to that radius about the initial head with t=B.
   All queried initial bits through N−1 agree: inside the
   crop by definition, outside because an originally black
   queried bit would violate Early and the displacement bound.
   `Early.copy` inducts on both the pose and all needed colors.
   Every rotation thus uses the **same** clipped orbit.
   Applying EastClock to the four white half-planes outside
   this square gives 42‖p_N−p₀‖∞ ≤ N+K(B).
2. For integer F changing by at most one on a grid edge,
   `Scale F L` means L(F(p)−F(q))≤42‖p−q‖∞. Thus a clipped
   window satisfies L(F(p_N)−F(p₀))≤N+K(B). The abstract
   transfer `Local.clock` upgrades that to N+C_L under
   **only** `Below F s N`: each actually queried initial
   mark has F≤F(p₀).
3. At the lift from a to a+1, use Early with B=a(Cₐ+a).
   Otherwise some initial-black query t>B has F(p_t)≤F(p₀).
   Let A≥0 be the maximum gain through t, first or otherwise
   attained at k≤t. The old clock gives aA≤k+Cₐ, and returning
   to the low contact costs at least A, so (a+1)A≤t+Cₐ.
   This pays the endpoint if it does not exceed that maximum.
   Else the first new maximum at j>t has gain A+1; reaching
   it costs j≥t+A+1. When A≥Cₐ+a this suffices for
   (a+1)(A+1)≤j; otherwise t>B≥a(A+1) gives the same.
   Thus the prefix pays in full. The new clock is invoked
   only on the strictly shorter suffix of duration N−j.
   A later site above the new peak was not queried before j,
   and if black there at restart would have been an original
   queried mark above F(p₀). Hence the suffix again satisfies
   Below. This is the strong induction in `Clock.lift`.
4. For the diagonal use F(p)=max(H,X+Y). For a sup-distance
   gap B use F(p)=−min(B,‖p−p_N‖∞). These are constant at
   their low values on A. Restart at i without losing Below.
   The cone is centered on the observed endpoint, so it
   measures distance to the actual nearby cells, not the
   result of projecting onto the axes separately.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `DelayedHighway`, `Symmetry` and their transitive imports on LEAN_PATH. Compile all 13 modules in manifest order. All 39 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c FORELAND.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < FORELAND.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 39
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

# LANYARD: exact blocks in a *finite* near-saturated record train

Namespace `LangtonsAnt.Pigment.Lanyard`. In one chart r,
`Block f r τ x N` means N successive physical spans, i=0,…,N−1,
at times τᵢ and positions xᵢ. They are first eastward arrivals
at consecutive eligible levels H=X+Y, rising by two each time,
with starting H>2·radius(f)+3. X,Y are the coordinates after
inverse quarter-turn. There is **no** separate axis-box freshness
or coordinate-monotonicity assumption. τ and x are represented
as total functions; only indices through N are constrained.

This packet proves a finite quantitative conclusion from the
local `Prices f`. The constructor `prices` needs exactly
`Topsail.Costs f` and `Rigging.No44 f`, discharged by the earlier
TOPSAIL and RIGGING certificates in the separate final adapter.
All statements about physical windows below use these local prices.

## The finite-window theorem

From index zero, consume one gap if it costs ≥28, else two
if their sum is ≥56, else three. Write c₀=0,c₁,… for the
successive cut indices. A **tile** is exactly one of

    [28]    [10,46]    [22,34].

These are the only possible settled blocks without a surplus.
No example realizing all or any of these words is asserted.
Each non-tile complete block costs at least two extra updates;
a triple necessarily starts [10,42] and pays ≥90 for three.
At the unique m with cₘ≤N<cₘ₊₁, let B be the number of
non-tile blocks among the m complete ones. Then `Block.bill`
gives, with d₀=0, d₁=18, d₂=4,

    τ₀ + 28N + 2B ≤ τ_N + d_(N−cₘ).

The terminal charge is applied **once**. In the two-gap case
the actual unpaid amount is exactly four. `Last.respect` and
`Stretch.respect` show that cut membership, the miss count at
the last boundary, and the completed stretches are insensitive
to any continuation of τ after index N.

For natural Q,L, `Block.stretch` gives **L consecutive settled
tiles** within the window whenever

    τ_N + 18 ≤ τ₀ + 28N + 2Q,    2(Q+1)L + Q + 1 ≤ N.

Indeed B≤Q. At most two gaps remain unpaid and each complete
block consumes at most two gaps, plus at most one extra for
an exceptional triple. Hence m≥(Q+1)L, and Q misses cannot
spoil all Q+1 disjoint L-block stretches.

## With the two-mark obstruction

If `¬Quay.Direct f 2`, there exists K such that the following
holds in **every** chart for blocks with H(x₀)>K in addition
to the high-record premises. The obstruction concerns failure
of the universal, arbitrarily distant two-mark completion for
the specific starting f, not a failed local opportunity.

`late` supplies `Clear τ N`: every gap is 20 or at least 24.
All exact tiles are singletons; no triple is needed. Then
`Block.final` improves the terminal allowance to eight, and
`Block.pure` finds **L consecutive actual gaps of length 28**
whenever

    τ_N + 8 ≤ τ₀ + 28N + 2Q,    (Q+1)(L+1) ≤ N.

By `Block.sky`, the endpoint displacement of this segment has
ΔX even and nonpositive, ΔY≥2L, and elapsed time exactly 28L.
This is a finite burst. It need not start by extending the prior
X or Y bounding box, and neither existence nor attainable length
of such bursts is claimed.

## Abstract infinite schedule, not a physical saturation claim

The separate sequence lemmas use `Tariff τ` (settlement,
debt ≤18 and zero-surplus classification). At **any** pair
i≤j, including incomplete prefixes, `Tariff.bound` gives
τᵢ−28i ≤ τⱼ−28j + 18. Thus τᵢ≤28i+C cofinally for fixed C
bounds all settled excesses above. They are nondecreasing
integers and eventually constant, so from some actual cut of
the original parse, every block is an exact tile. Conversely
this tiling implies the cofinal bound. Otherwise τᵢ−28i tends
to +∞. `Tight.profile` identifies the only late excesses:
the settled plateau M, M−18 or M−6; the two dips force 46
and 34 next. The same abstract argument applies to any
infinite series that satisfies the local premises.

**No fixed-start physical infinite saturation is possible**:
the already published axis-forty-two bound gives
42‖p(t)‖∞ ≤ t+C_f, so even 21H(p(t)) ≤ t+C_f. An infinite
rise by 2i at time ≤28i+C cofinally would contradict this.
That independent global estimate is not an imported premise
of the finite-window argument, and does not by itself bound
the length of bursts begun arbitrarily late.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `DelayedHighway`, `TackPotential`, `MastWindow`, `SpritVerified`, `PennonPair`, `RiggingRate`, `MastTick`, `KeelsonAxis` and their transitive imports on LEAN_PATH. Compile all 23 modules in manifest order. All 59 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c LANYARD.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < LANYARD.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 59
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

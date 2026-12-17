# Width-fifteen obstruction to a nonstandard read period

For every consistent word of length P with zero total x+y drift,
the certified span theorem implies

* layerWidth ≤ 15 → the canonical finite realization eventually has the standard 104-step highway;
* layerWidth ≤ 15 → 104 divides P;
* 104 does not divide P → layerWidth ≥ 16.

The hypotheses use x+y on the phase frame, i.e. maximum minus minimum
over one period. The span limit of fifteen allows sixteen lattice levels.
No finite input board for the word is assumed. The proof constructs one:
the precomputed 2P prescribed cycles leave a finite board and choose a
moving origin. The transverse coordinate of every subsequent position is
**exactly** the corresponding phase layer, since every full drift has
weight zero. The eventual 104-step diagonal period and the original
physical period P on this same realization force divisibility via
`HighwayFrom.period_dvd_of_diagonal104`.

`LangtonsAnt.Fourteen.Certified.sixteen_144 h hd` is the specialized
lower bound when P=144 and the drift is (2,−2). This removes span 14
without either of its cut checks. It does **not** exclude span 16 on its
own. No claim of a width bound for arbitrary words or of general eventual
capture for arbitrary finite boards.

The first file is a small parametric reduction. The second links to the
completed `FourteenCertifiedSpan` module; no numerical table is evaluated
here. Reuse its verified imports (including the accepted q32 certificate)
and the axial-period `ReadTail` package. The second link can require
about 1.7 GiB resident memory; do not re-evaluate any numerical certificate
just to compile this adapter.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `UnitDiagonalExtremal`, `PeriodicWordRealization`, `HighwayEntrance`, `ReadTail`, `FourteenCertifiedSpan` and their transitive imports on LEAN_PATH. Compile all 2 modules in manifest order. All 11 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c FOURTEEN-PERIOD.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < FOURTEEN-PERIOD.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 11
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

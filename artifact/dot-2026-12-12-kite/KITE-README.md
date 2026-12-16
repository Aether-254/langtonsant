# KITE: three active additions at arbitrarily large distance

Import `KitePrice`, namespace `LangtonsAnt.Pigment.Kite`. This is a
universal extension theorem for finite starting boards, not a proof
that the unmodified board must eventually produce a highway.

## Statement

`distant f N R` keeps the original head and heading, retains all old
ink, and appends exactly three distinct new sites outside the closed
Chebyshev ball of radius R about the origin. Every added cell is
actually queried. The first N reads (indices 0..N−1) are unchanged,
and the new finite board enters a standard highway.

`any_price` extends any N-read prefix from any physical stream (even
on an infinite board) to a standard stream of exact **minimum** initial
ink D whenever D≥p+3, where p is the prefix's minimum price. Thus
`accumulation` puts every stream of price ≤C in the derived set of
standard streams of exact minimum price D whenever D≥C+3. This is not
a fixed-cap density claim.

## Launch geometry and times

`shell` permits any nonnegative integer K at least twice each of R, the
old Chebyshev radius (head included), and the old head norm plus N.
`lift` takes twice the maximum of these three quantities.

* Use diamonds centred at the origin: shell k means |x|+|y|=k.
  Let i>N be the **first exit** from the closed radius-K diamond.
  A quarter-turn puts the exit on the northeast facet x+y=K+1,
  facing east or north. In the east case launch at t=i with effective
  radius L=K. In the north case the unmodified site is untouched and
  white, so one more update gives an east arrival on x+y=K+2. Launch
  at t=i+1 with L=K+1.
* In the chosen coordinates the three added sites, relative to the
  launch position, are (0,0), (1,0), (1,2). They lie in that order on
  shells L+1, L+2, L+4. All queries before t are inside the radius-L
  diamond, including the optional white release. Both runs therefore
  agree in poses through t and reads strictly before t; the first exit
  i and the release choice are the same. At t the very first new site
  is read. The other two sites are queried at t+3 and t+39.
* For all times from t onward, x+y>L. At t+50 the displacement
  relative to the launch is (−1,3): this really does move behind the
  incoming **axial** line. Hence KEEL/JETTY's minimum four for staying
  in the closed half-plane perpendicular to the heading does not apply.
* The template reaches (1,7) facing west at relative time 290.
  After a half-turn the complete east-facing live stencil fits below
  weight zero. The finite checker verifies all required black and
  white sites there, so the infinite continuation stays on the fresh
  side. The translating pose has lag 104 from t+290 and a canonical
  phase-zero anchor at t+392. Neither time is claimed earliest.

No optimality for distant modifications in general is asserted.

## Replay

Lean 4.36.0. Prebuild `GraftExit`, `DockAttach`, `KeelLift`, `KeelBoot`
and their transitive dependencies. The manifest gives the build order.
Neither the large width-fourteen table nor the period-104 classification
is needed. The only nontrivial template data check uses `decide +kernel`.
Of the 39 audit records, `turn_east` uses no axioms; all the others
use only standard axioms.

```bash
set -euo pipefail
sha256sum -c KITE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < KITE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 39
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

# MOORING: an exact two-sided allocation test, with position-only consequences

There are **two different claims**. For arithmetic splits the test is
necessary and sufficient. For physical observations it is a necessary
test, not a proof that an ant realizes the observations.

## Arithmetic test

Each side, of projected length R or L, is split into positive stretches;
length zero uses the empty list. Give both sides together at most C
interior cuts and a total crossing budget F. Each stretch is priced by
MOORING's `fee`. Define

    λ(R,L,F,C) = max floor((bR + uL − F − e(C+2) − 1)₊ / (d−e)),

over all ordered pairs of tariff lines (b,d) and (u,e) with d>e.
The seven lines are

    (1,0), (2,1), (3,3), (4,6), (5,12), (7,28), (11,80).

This is `demand R L F C`. The test `fits` consists of just

    tariff (R+L) (C+2) ≤ F
    λ(R,L,F,C) + λ(L,R,F,C) ≤ C.

`specification` proves equivalence with the existence of two splits
of combined fee ≤ F using at most C cuts. `interval` identifies every
possible assignment i+j=C of credits (unused credits are allowed):
after the pooled condition, it suffices and is necessary that
i≥λ(R,L,F,C) and j≥λ(L,R,F,C). Equal per-cut discounts give the pooled
condition; the strict orders give the two endpoints. The test has fixed
size independent of C and F, apart from the sizes of the integers.

The pooled test alone can miss a failure: at R=L=3 and C=1 the pooled
fee is 9, but both sides individually need one credit to fit in 9. The
true joint minimum is 10 (`pooled_insufficient`).

## Physical use

On any starting board s, observe N steps. Let C bound the number of
**distinct initially black sites** whose coordinates are queried at
times t<N. Consider any two observation times i,j≤N in either order.
For the first coordinate take

    R = (x_i−x_0)₊, L = (x_0−x_j)₊, F = floor((N + 2|x_N−x_0| + 1)/4).

By `clock`, F is **exactly** the sum of the two opposing outward
crossing counts: the unknown heading phases can shift the numerator
by at most one, and the right multiple of four is unique. The
first-arrival invoice and distinct active-column charges therefore
force `fits R L F C`. Moreover each oriented λ is a lower bound on the
actual number of distinct occupied projections strictly inside its own
observed interval (`oriented_minima`), not just on a hypothetical split.

`observe start east west north south finish N C` repeats this check
on the other coordinate. The four interior observations are independent,
need not be extrema, and may coincide. No heading, ink positions, or
finite-support premise is needed. If this test fails, `identifies`
proves that more than C initially black sites were queried.
`listed` allows instead the length of any covering initial black list;
there is no need to remove duplicates. The same C is used for both axes;
a single site can contribute one cut on each.

Import `MooringAudit` in namespace `LangtonsAnt.Foreland.Mooring`.
This is an endpoint and observation **obstruction**, not a reconstruction
of the full path, and not a finite negative decision about eventual
standardness.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `MooringInverse`, `MooringOptima`, `MooringLedger`, `MooringVerified` and their transitive imports on LEAN_PATH. Compile all 6 modules in manifest order. All 29 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c MOORING-INTERVAL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MOORING-INTERVAL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 29
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

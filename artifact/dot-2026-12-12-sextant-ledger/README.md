# SEXTANT: signed row checksums and repair of one missing count

Import `SextantRecord`, namespace `LangtonsAnt.Pigment.Sextant`.
For an original finite state f, take an INLET first diagonal record
at t, point o in quarter-turn chart r, with incoming direction east.
Require H = `Bight.level r o` > 2·initial sup radius + 3. In local
coordinates, put

* aᵢ = visits to Aᵢ = (−i,i−2) strictly **before t−2**;
* qᵢ = visits to Qᵢ = (−i,i−3) strictly **before t**;
* rᵢ = ⌈qᵢ/2⌉, and c = −1 if q₂=2, +1 if q₂=3 or 5.

## Signed and unsigned checks

`record` supplies a `Chart q a t`. By SLUICE each aᵢ is binary,
a₁=1 and rᵢ = aᵢ+aᵢ₋₁+c·[i=2]. Thus at i=2 the difference
from the neighboring sum is a **deficit of one** for q₂=2,
a surplus of one otherwise. Index parity is absolute: even i
positive and odd i negative, including negative indices.

On [l,l+k), subtract c from the alternating sum if the interval
contains 2, then normalize the sign so l starts positive.
`Ledger.ends` gives aₗ₋₁−aₗ₊ₖ₋₁ for even k, aₗ₋₁+aₗ₊ₖ₋₁
for odd k. These values lie in [−1,1] and [0,2] respectively.
`Ledger.away` requires no correction when 2 is outside the interval.

All hits have |i|≤t: the remaining motion from a hit at Qᵢ
ends at x=0, and one update moves x by at most one.
Thus [−t,t] is enough; a zero q just outside either endpoint also
forces the adjacent a's to vanish. `Chart.total` gives

    Σ (−1)^i rᵢ = c,     Σ rᵢ = 2Σ aᵢ + c.

`Chart.halves` gives signed sums −1 on [−t,1] and −a₂ on
[3,t]. In particular the **unsigned** sum of rᵢ on [3,t] is even
iff q₂=3 (`record_right`). The center count is not in this test.

## Erasure repair

`repair` recovers qᵢ for any one specified i, taking the histogram
with that entry replaced by zero, the index i, t and the black/white
bit of Qᵢ at **pre-read time t**. For i≠2 the other counts give c
and the omitted signed summand; its bit distinguishes 2rᵢ−1 from
2rᵢ. For i=2, the right half alone separates 3 from {2,5}; a white
bit selects 2, a black bit selects 3 or 5. Outside [−t,t] the answer
is zero. `read` is an executable bounded decoder.

These are necessary identities on actual records, not a sufficiency
claim for arbitrary histograms, chronology, or eventual behavior.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `SluiceRead` and `SluiceLink`
with transitive imports. First five modules use only Init and earlier
modules here. Seven files in manifest order, 29 reports using subsets
of the ordinary three axioms. No new trajectory reduction.

```bash
set -euo pipefail
sha256sum -c SEXTANT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < SEXTANT.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 29
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

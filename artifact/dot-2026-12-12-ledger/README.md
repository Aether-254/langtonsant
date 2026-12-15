# Exactly when a read prefix certifies a translating clock

Import `LedgerCheck`, namespace `LangtonsAnt.Pigment.Ledger`.

A bounded clock family fixes T and B. A positive start translates
in both **position and direction**, from some time ≤T and with
some positive period ≤B. Equivalently it translates from T with
such a period (`By.early`). One can also fix the positive period P.
The drift, location, incoming heading and initial support radius
are not supplied to the observer.

## Prefix criterion

Consider a genuine n-color prefix from a finite initial black set
of size at most C, represented without duplicates. It certifies a
positive verdict if every realization of those same reads within the
cap is positive. **Exactly** two conditions are required:

1. The actual start is positive.
2. It has exactly C initial black sites and every one of them was
   queried in the first n reads (indices 0 through n−1).

`family` and `clock` prove this for bounded families and fixed
periods. Revealing the initial pose, hence the entire observed pose
history through move n, cannot improve it. With the exact count
known, use that count as C. Without any count cap, one new distant
mark can always spoil a positive verdict (`no_cap`).

`model` reconstructs the least initial ink from a prefix alone, with
a normalized pose. `future` gives the same exhaustion criterion for
forcing the full future read stream, even for nontranslating starts.
`reconstruct` gives literal state recovery with count and pose.
For necessity, erase an unseen initial mark if preserving exact
count, then reinsert beyond a finite prefix of the resulting orbit
that pins every possible positive extension to the same stream.
Escape from finite sets supplies a fresh later contact and the
changed color forces rejection. The argument does not require that
erasure preserve or destroy the clock.

## Active-site bound

For a finite-support state translating with period P > 0 and drift v
from time T, put L = |v₁| + |v₂| and J = floor((P+L)/(2L)). The drift
is nonzero. `active` proves that every initially black site **ever**
queried is queried strictly before **T + J(P−L)**. No distance or
first-contact bound applies to unused marks. The proof compares
both arcs of one period in a signed coordinate, then propagates
any too-late first query into infinitely many first queries of the
same color. Finite support forbids black in that case.

## Executable positive tests

`clockTest T P C xs` and `familyTest T B C xs` use only the caps
and the finite read list. They check the recovered state using the
existing footprint checker. `clock_sound` and `family_sound` prove
equivalence to universal positive certification on genuine samples.
`clock_exact` and `family_exact` give the pointwise criterion above.
`last_chance`: if any prefix will certify the family, the first
T + B² reads already certify it. `last_fixed` gives the stated
drift-dependent bound for a translating start with exact count.
The bounds are sufficient, not asserted sharp in P and L.

A **false** test result is lack of a positive certificate. It need
not mean a negative start. Every negative start has a finite
obstruction (`negative`, `clock_negative`), without a uniform
length claim. No result here decides arbitrary eventual onset.

## Replay

Lean 4.36.0. External imports: `FuseTrace` (Pigment Fuse packet),
`BoundedMemory` and `DelayedHighway` (repository), and for the
last adapter only `ChordDecision` (Chord decision packet). Prebuild
these and all their dependencies; use absolute compiled-directory
paths in `prior_olean_paths`. The 15 sources are in build order.

```bash
set -euo pipefail
sha256sum -c LEDGER.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < LEDGER.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 57
test "$(grep -c 'does not depend on any axioms' "$out/audit.log")" = 1
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

One report (`Pinned.reject`) is axiom-free. The other 57 use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

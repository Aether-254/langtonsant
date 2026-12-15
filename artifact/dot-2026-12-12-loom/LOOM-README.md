# Three-arm Boolean order and dual-rail equality

Import `LoomDual`, namespace `LangtonsAnt.Pigment.Loom`. For bit
strings x,y,z of **equal** length m, use the explicitly aligned word

    triple x y z = left(x) ++ up ++ middle(y) ++ across ++ high(z).

Read 1 for black, 0 for white. With T(0)=0110 and T(1)=1001, the
first arm writes T(0)T(xᵢ) in ascending order, the middle arm writes
T(not yᵢ)T(not yᵢ) in **reverse address order**, and the final arm
writes T(1)T(zᵢ) in ascending order. Each address occupies eight reads
per arm. The caps are 0110101011011010 and 0110010100100101, each
16 reads. The total length is 24m+32.

## Checked claims

* `order`: a physical realization exists iff xᵢ≤yᵢ≤zᵢ at every
  address. `ground` and `roof` prove the two nested separation
  invariants, and `clear` joins them on their common middle arm.
  Both sorts of mismatches force equal-bit first returns. In the
  second pair, the proof peels addresses from the other end.
* `price`: in allowed words all 24m+32 sites are distinct; exactly
  12m+16 initially black sites are read. `exact_count` adds the precise
  condition C≥12m+16 for an origin/north realization with exactly C
  distinct marks. Unread initial marks are permitted.
* `equal_rails`: replacing each input bit b by the two-bit address
  (b,not b) makes physical realizability equivalent to x=y=z.
  At original input length n the word has 48n+32 letters, and
  `exact_rails` adds exactly C≥24n+16 for the prescribed-count case.

This is a characterization on a family with supplied equal lengths
and boundaries, not a parser for arbitrary bitstrings. No independent
grammar-complexity conclusion is needed for the proofs.

## Replay

Lean 4.36.0. Prebuild `QuiltForm`, `QuiltLoop`, `CalyxAbide`,
`CalyxSquare` and `OrchidSimple` with dependencies. The eight sources
are in build order.

```bash
set -euo pipefail
sha256sum -c LOOM.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < LOOM.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 31
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 31 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

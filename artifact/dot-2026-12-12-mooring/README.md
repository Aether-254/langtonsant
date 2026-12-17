# MOORING: the minimum clean-gap crossing bill

This is an exact arithmetic optimization, **not** a claim that any
ant attains the resulting traffic. Import `MooringOptima`, namespace
`LangtonsAnt.Foreland.Mooring`.

The fresh-gap fee for n projected columns is
`fee n = FreshPieces.due n + 4(n−13)₊`. Its successive prices are
1, 2, 3, 4, 4, 4, 5, 5, then five 7s, then 11 forever.

For r columns and m ordered **nonempty** stretches, minimize the sum of
these fees over all splits. Equivalently, when r>0 the m−1 internal
boundaries may be placed at distinct integer columns strictly between
the two endpoints. The splits are feasible exactly for 0<m≤r, or
r=m=0 (the empty split). This is `feasible`.

**Minimum.** `minimum` proves the exact value:

```text
tariff r m = max(r, 2r−m, 3r−3m, 4r−6m, 5r−12m, 7r−28m, 11r−80m).
```

The formula is defined outside the feasible region as well; no
minimizing split is then asserted. For m>0, `parts` takes m−(r mod m)
copies of floor(r/m) followed by r mod m copies of floor(r/m)+1.
The quotient and successor share a supporting line. On a feasible
split this proves attainment by positive lengths, with no rounding
loss.

**All minimizers.** `optimal_iff` says a feasible list of lengths is
optimal iff a single pair (b,d) from

```text
(1,0), (2,1), (3,3), (4,6), (5,12), (7,28), (11,80)
```

has b·k = fee(k)+d at every length k in that list. This does not
require all lengths to be equal or differ by at most one. Each
affine deficit is nonnegative, so equality of the sums forces
equality term by term. `exact_iff` also allows zero lengths for
the separate nonnegative-length interpretation.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `CapstanAbstract` and their transitive imports on LEAN_PATH. Compile all 5 modules in manifest order. All 20 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c MOORING.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < MOORING.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 20
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

# Growth bounds and a finite upper-rate witness

Import `CalyxSearch`, namespace `LangtonsAnt.Pigment.Calyx`. Write L(n)
for the number of distinct length-n read words (indices 0 through n−1)
compatible with some initial board. This is `(Prism.tree n).length`.
By the finite dictionary theorem it does not matter whether arbitrary
boards or just finite-support boards are allowed. There is no fixed
support cap in L(n), and the words need not come from a single orbit.

## Two-sided bounds

All statements in Lean use natural numbers. For every n,

    106^n ≤ 47^n · L(n)^2                 (lower)
    1501^n ≤ 1000^n · L(n)                (growth, first part)
    10^n · L(n) ≤ 14 · 17^n               (exponential)

Thus √(106/47)^n ≤ L(n) ≤ 14·(1.7)^n, with the radical applying to
the base. The upper bound holds for every `Gloss.dictionary n C` too.

1. A first return to a site must read the complement of its previous
   bit. `physical` transports the local test to every contiguous subword.
2. `eye` remembers a suffix using 29 change-pattern states together
   with the final bit. The start state remembers one letter. For each
   of 116 transitions, `checked` proves by definitional equality that
   it keeps a suffix or detects a forbidden four- or eight-step return.
   These tests are necessary, **not** asserted sufficient.
3. For state i the weight w(i) is at least 893, and rejected branches
   have weight zero. The two successor weights sum to at most 17/10
   of w(i). The start weight is 10,000. This gives the upper bound by
   induction and the two initial-bit choices.
4. `product` proves L(n+k) ≤ L(n)L(k), so `iterate` gives
   L(nm) ≤ L(n)^m. In particular L(2nm) ≤ (L(n)^2)^m. The ORCHID
   lower bound at 2nm now gives

       (106^n)^m ≤ 80 · (47^n · L(n)^2)^m

   for every m. An elementary integer amplification removes 80.
   This argument strengthens the unrestricted bound; it does not
   assert submultiplicativity at an unchanged fixed budget.

## The one-sided search

For q>0, `search p q fuel` checks whether q^k L(k) < p^k for some
k<fuel. `strict` proves that such a finite witness exists iff

    for every C, eventually C · q^n · L(n) < p^n.

Given a positive test at k, `certain` and `threshold` give the explicit
validity threshold ((C·(2q)^k)·(q^k·L(k))+1)·k. Thus the search succeeds
for p/q>17/10, never succeeds for 47p²≤106q², and characterizes strict
upper rates without introducing real numbers. Failure at any finite
fuel does not rule out a later witness. No equality decision or efficient
enumeration is claimed.

## Replay

Lean 4.36.0. Prebuild `LangtonsAnt`, `GlossAfter`, `PrismTree`,
`OrchidBare`, `OrchidDictionary` and their transitive dependencies.
All ten sources are in build order. No width-fourteen table is used.

```bash
set -euo pipefail
sha256sum -c CALYX.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < CALYX.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 42
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

There are 42 reports. `Net.transfer`, `begins`, `fee` and `afford`
use no axioms; the other 38 use only subsets of `propext`,
`Classical.choice` and `Quot.sound`.

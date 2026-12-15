# Boolean containment inside the physical read language

Import `QuiltMachine`, namespace `LangtonsAnt.Pigment.Quilt`. Here 1 is
a black read, 0 a white read. For arbitrary bit lists x,y of the
same length n, concatenate `left x` (8n bits) and `right y` (8n+12 bits).

**Exact matrix** (`containment`, `priced`, `exact_ink`):

* Some board realizes the concatenation iff xᵢ implies yᵢ at each
  address, that is, the 1-set of x is contained in the 1-set of y.
* A finite board with at most C initial marks realizes it iff this
  containment holds and C≥8n+7. The same iff holds for exactly C
  distinct marks, even at the origin facing north. Extra marks may be
  unobserved. In allowed pairs all 16n+12 queries are distinct, and
  exactly 8n+7 initially black sites are queried (`value`).

## Geometry and cross checks

Use tiles T(1)=1001, T(0)=0110. The eastbound arm writes T(0)T(xᵢ)
for each bit from left to right. The return arm begins with the cap
101011011010 and then emits T(not yᵢ)T(0) in reverse address order.
The spacers keep adjacent addresses independent.

`interior` proves a disjoint nesting invariant for compatible pairs.
At a forbidden pair (1,0) the return arm queries the second site of
the lower 1 tile with a 0 **again**. The intervening walk avoids the
site, so the new value must be 1. `nested_real` lets the proof first
establish compatibility of every inner pair before applying this
return test. Consequently every diagonal concatenation is allowed,
but for any two distinct indices at least one cross concatenation
is impossible, even on an infinite board (`cross`).

## Automata

`rank` gives the **exact** minimum 2^n number of Boolean rectangles
for the encoded containment matrix. This is a Boolean cover number,
not an assertion about the optimal state count on the entire language.

`NFA.at_cut` uses states on accepting paths after 8n reads as rectangle
witnesses. `NFA.unrestricted` and `NFA.horizon` give a **lower** bound
of 2^n states even if a nondeterministic automaton only has to be
correct on length 16n+12, for the full language or for a fixed C
dictionary with C≥8n+7. The cap here grows with n. `NFA.nonregular`
rules out a fixed finite nondeterministic recognizer at all lengths.
The formal machine has arbitrary initial/final state predicates,
with one edge per read.

## Replay

Lean 4.36.0. Prebuild `QuillTile`, `QuillShelf`, `CalyxSquare`,
`OrchidSimple` with dependencies. The six sources are in build order.

```bash
set -euo pipefail
sha256sum -c QUILT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < QUILT.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 28
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 28 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

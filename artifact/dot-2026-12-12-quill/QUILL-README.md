# Exact finite read histories require unbounded deterministic memory

Import `QuillMachine`, namespace `LangtonsAnt.Pigment.Quill`.
The language consists of read words, not direction or position
observations. `Calyx.Real xs` means that some board realizes exactly
that prefix. By `Prism.tree_iff` and `Gloss.exact_count`, arbitrary
boards give the same finite-word language as finite-support boards.

## Results

* `Machine.nonregular`: no fixed finite deterministic machine recognizes
  the language at all lengths.
* `Machine.unrestricted`: even a machine required to be right **only at
  length 8n+10** needs at least 2^n states.
* `Machine.horizon`: the same conclusion holds for membership in
  `Gloss.dictionary (8*n+10) C` whenever C≥4n+6. At that fixed length
  this dictionary is both the at-most-C and the exactly-C language.
  The latter allows invisible initial marks. This is not a lower bound
  with C fixed independently of n.
* `states`: at least 2^n summaries are already needed after exactly
  4n observations, on simple prefixes of price exactly 2n, if they
  determine legality of every continuation of length exactly 4n+10.

## Addressing one bit

From the origin facing east, encode n bits by concatenating four-letter
tiles: 1 becomes 1001 and 0 becomes 0110. Both advance two columns;
only the 1 tile at position i (zero-based) queries (2i,1), reading 0.
All 4n sites are distinct and 2n are initially black.

For r=n−1−i, append 10101101, then r copies of 0110, then 10101.
The ant climbs at the eastern end, returns above the row and arrives
at (2i,1). `approach` proves no query so far was repeated, `target`
characterizes membership of the final arrival among the prior queries,
and `available` proves the exact next-bit rule: a stored 0 permits
either final bit, but a stored 1 forces a 1 by the flip. So appending
a final 0 distinguishes the tiles in 4r+14 ≤ 4n+10 additional queries.

To reduce to a **fixed** continuation length, continue the allowed
script on its least finite realization. That board uses 2n+2r+8≤4n+6
marks; padding does not increase its *initial* count. Every extension
of the other script is impossible on any board. This establishes all
pairwise distinctions, including a common continuation for each pair.

## Replay

Lean 4.36.0. Prebuild `OrchidBare`, `OrchidSimple`, `CalyxAbide`,
`CalyxSquare` with dependencies. The seven sources are in build order.

```bash
set -euo pipefail
sha256sum -c QUILL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < QUILL.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 36
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 36 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

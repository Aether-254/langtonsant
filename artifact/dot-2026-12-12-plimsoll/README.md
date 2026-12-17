# PLIMSOLL: displacement priced by distinct dirty columns

In `LangtonsAnt.Foreland.Plimsoll`, write (p_i) for the pre-read
position of the ant at time i from any starting state s, and let A
be the set of initially black sites among (p_0,...,p_{N-1}).
The list `active s N` enumerates A without repetition. This is not
the number of black reads on the changing board. No finite-support,
radial, eventual, translation, heading or regularity hypothesis is used.

* `physical`: `42 ‖p_N − p_0‖∞ ≤ N + 321 (|A| + 1)`. Also `listed`
  for any supplied covering list. `window` applies at every offset i,
  counting the initial colors of *that window*, i.e. colors of the
  board after i updates.
* `directional`: let F(p) be any of x, y, −x, −y (rotation r = north,
  east, south, west respectively). For D the set of **distinct** F-values
  of sites in A **strictly between** F(p_0) and F(p_N) in the increasing
  direction,
  `42 (F(p_N) − F(p_0)) ≤ N + 321 (|D| + 1)`.
  D is empty when F(p_N) ≤ F(p_0); reverse the axis for that direction.
  `columns_iff`, `projection` give this exact interpretation and |D| ≤ |A|.

**Argument.** If no originally black site in a strictly eastern column
is queried before N, erase everything strictly east of the head's column.
The actual positions, directions and needed colors are preserved through
time N. The fresh-cut clock from FORELAND gives the one-interval fee 321.
Otherwise pick the rightmost such active column U, and split at its
first arrival j (not necessarily the black contact): j ≤ i < N for a
witness contact i. The prefix queries at times [0,j) lie strictly west
of U; deleting U from the covering list shortens it by one. In the
suffix, earlier flips are only west of U and the original active ink is
at or west of U, so erasing **strictly** east of U is valid. The read at
j in U itself is retained. Strong induction thus pays one fee per
column plus the initial fee. First stopping at the target column itself
allows its omission from D; rotating gives the other three axes.
Neither the endpoint read at N nor any hypothetical read introduced
after clipping is assumed white.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `ForelandAxis`, `ForelandRestart`, `ForelandJump`, `ForelandVerified` and their transitive imports on LEAN_PATH. Compile all 7 modules in manifest order. All 25 printed reports use subsets of propext, Classical.choice and Quot.sound.

```bash
set -euo pipefail
sha256sum -c PLIMSOLL.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < PLIMSOLL.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 25
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

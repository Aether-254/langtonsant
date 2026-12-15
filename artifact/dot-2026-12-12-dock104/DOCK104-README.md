# DOCK104: sharp price for immediate protected lag-104 starts

Import `Dock104`, namespace `LangtonsAnt.Pigment.Dock`. The rotation-
and translation-invariant `Protected` condition requires all queries
from time zero to stay in the closed forward half-plane of the initial
heading. A variation only in the backward open half-plane is irrelevant.

* `immediate_reads` and `immediate`: if the read stream is periodic
  with lag 104, or the pose translates with lag 104, **from time zero**,
  every finite list covering the forward initial ink has length at
  least 13. At ≤13 the read phase is fixed (offset 78 of Seal.hue,
  offset 80 of standardColor). No finiteness behind the line is needed.
* `equality`: a complete initial black list of length ≤13 under the
  pose hypothesis determines the state up to rotation and translation.
* `sharp`: a finite protected time-zero lag-104 launch with at most C
  black cells exists iff 13≤C.

These lower bounds do not cover a transient before lag-104 motion;
they also do not assert a minimum cost for modifying a distant board.

Lean 4.36.0; prebuild `DockLower`, `Fuse104` and their dependencies,
including the period-104 classification. All four audit reports use
only standard axioms. No width-fourteen table is used.

```bash
set -euo pipefail
sha256sum -c DOCK104.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < DOCK104.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 4
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

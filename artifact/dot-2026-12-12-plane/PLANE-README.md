# PLANE: three marks are sharp for a launch behind a supporting line

Import `PlaneSharp`; namespace `LangtonsAnt.Pigment.Plane`. Write
`pᵢ` for the head position at time i **before** that query. A side is
a closed half-plane through **p₀**, with a nonzero integer normal d:
`d · (pᵢ − p₀) ≥ 0`. A designated normal need not be specified
in advance.

* `ring`: suppose at most two sites black on the starting board are
  queried during indices 0,…,252. There is one list of eight indices
  in 0,…,253 (repetitions allowed) such that **for every** nonzero
  integer d the list has a strictly negative and a strictly positive
  projection. `common` gives the eight tests in the frame in which
  the initial heading is east: both strict signs on each coordinate
  and every closed quadrant with the origin excluded. The same
  indices work simultaneously, not a fresh replay per line.
* `horizon`: among finite boards with at most two initial marks,
  an m-position prefix in *some* side exists iff m ≤ 253. In the
  east frame the marks (−1,0), (−4,−1) attain this, with x+y ≤ 0
  through index 252 and x+y > 0 at index 253 (`latest`).
* `plus_bounds`, `minus_bounds`, `Sharp.criterion`: rotate the
  initial heading to east and take displacements from launch.
  For budgets 0,1,2 the latest possible first strict exit index
  from x+y ≥ 0 is 1,11,73; from x−y ≥ 0 it is 3,23,75. Witnesses
  use the corresponding prefixes of [(0,0),(1,0)] and
  [(0,−1),(0,−2)]. All upper bounds use only the encountered
  initially black sites at indices **strictly below** the deadline.
  The deadline position itself need not have been read.
* `diagonal`, `minimum`: a perpetual launch in either designated
  diagonal side, or in some side, exists under initial list budget c
  iff c ≥ 3, with or without requiring eventual standardness.
  KITE's (0,0),(1,0),(1,2) works for x+y ≥ 0. For x−y ≥ 0 use
  (0,−1),(0,−2),(2,−2): the first white step leaves just one
  additional point strictly behind KITE's line in the new frame.
  `protected_min` needs only coverage of the first 253 queries.

A coverage list may repeat points. Unqueried ink may be arbitrary,
even of infinite support, in the upper time bounds. `PlaneSearch`
branches on first visits and charges each newly found initial black
site once. A missing grid transition never counts as a successful
test. `PlaneTrace` checks attaining trajectories separately. The
only numerical search here is kernel reduction in `PlaneData`.
This does not settle whether two distant additions can work when
the trajectory crosses the boundary and uses earlier ink.

## Replay

Lean 4.36.0. Prebuild `JettyMask`, `JettyTrace`, `JettyFrame`
and `KiteData` with transitive dependencies. The ten files are in
build order. No width-fourteen table is used. Of the 49 reports,
`Plane.now` uses no axioms; all others use only subsets of the
three usual axioms.

```bash
set -euo pipefail
sha256sum -c PLANE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < PLANE.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 49
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

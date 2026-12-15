# Fourteen distant additions give a standard completion

Import `GraftWords`, namespace `LangtonsAnt.Pigment.Graft`. Distances
are Chebyshev norms from the origin, and N reads are taken at
times 0 through N−1.

## Finite-board graft

For **every** finite initial board f with any starting pose, and for
arbitrary N and R, `distant` gives another initial board g:

* the same starting head position and heading, and the same N reads;
* precisely the old black list followed by fourteen pairwise distinct
  sites, each initially absent and each of norm greater than R;
* eventual standard behavior on g, unconditionally.

This is a fixed new input from time zero. Nothing is inserted during
the evolution. If f has a duplicate-free list, g does as well.

More precisely, choose **any** K at least `Palette.radius f` and
at least the initial head norm plus N. The first exit from the closed
K-square occurs at a finite t>N. Rotate the exit direction to east:
the head at time t is (K+1,Y), |Y|≤K, while the entire earlier path
and the old initial support lie in x≤K. The appended list
`extra K r Y` is the fourteen-dot seal stencil rotated back into the
original coordinates. Its norms range from K+1 to K+6, with both
endpoints attained (`Installation.placement`).

`Exit.kept` proves agreement on the entire prefix **before** t.
`launch` proves the correct color of **every** site in the infinite
live footprint, including the required white cells. No site there
was queried earlier. `Installation.motion` shows every subsequent
query stays in this footprint, in particular in x≥K+1.
`Installation.sides` gives the exact inside/outside equivalence.
In the rotated frame the pose starts translating by (2,−2) every
104 moves at t. This is phase two of the canonical read word, so
a phase-zero `StandardHighwayFrom` witness occurs at t+102. Neither
the earliest onset nor a minimal number of additions is claimed.

## Read languages and topology

* `unrestricted`: every finite physical read word, even from an
  infinite initial board, is a prefix of a finite standard orbit at
  the origin facing north. Exactly fourteen more marks than the
  minimum prefix price suffice. `budgeted` similarly lifts any word
  in the C-dictionary to a standard input of exact size C+14.
* `roads_dense` and `roads_perfect_limit`: both the closure and the
  set of limit points of finite standard read streams equal the
  full physical tape space.
* `exact_density` and `cap_density`: every stream of initial cost at
  most C is approximated by finite standard streams of exact cost
  budget C+14 or at most C+14, respectively. Here “exact” means a
  realization at that count, not a minimality assertion.

The slack matters. This does **not** establish density inside an
unchanged cap and does **not** establish the highway conjecture.

## Replay

Lean 4.36.0. Prebuild `PaletteRadius`, `DelayedHighway`, `SealBadge`,
`LedgerSpare`, `SealPhase`, `StrataDensity` and `ChronicleTopology` with
their transitive dependencies. All eight sources are in build order.

```bash
set -euo pipefail
sha256sum -c GRAFT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < GRAFT.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 47
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 47 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

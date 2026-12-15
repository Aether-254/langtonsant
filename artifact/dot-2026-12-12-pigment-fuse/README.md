# Immediate translation: exactly eleven initial black sites

Import `Fuse104`; namespace `LangtonsAnt.Pigment.Fuse`.

* `cover` applies to **any** state with `HighwayFrom s 0 104 v`
  if a finite list covers all its initially black cells. Every such
  list has length at least 11. At length 11 the initial state must
  equal one of two specified states up to a quarter turn and a
  translation. This includes arbitrary headings and drift vectors.
* `translation_cases` and `periodic_cases` are if-and-only-if results
  for a finite state with initial list length at most 11. The two
  classes `First` and `Second` are disjoint (`different`). Both have
  duplicate-free 11-point representatives translating by (2,−2)
  every 104 steps from **time zero** (`sharp`).
* `phase_profile` computes the smallest support realizing each cyclic
  rotation of the certified infinite read word. Offsets are counted
  from the east-facing reference phase two. The minimum 11 occurs
  only at offsets 12 and 83 (certified phases 14 and 85), and the
  maximum 22 only at offset 39 (certified phase 41). At each phase
  the minimum realization is unique up to the stated isometries
  (`Signal.tight`, `rigid`). The two explicit representatives can be
  displayed with `#eval (bare 12).black` and `#eval (bare 83).black`.

These are **not** lower bounds on initial ink when a transient is
allowed. In particular nothing excludes the blank start from
eventually becoming standard. The 11-to-22 counts concern the read
sequence with a given phase and pose, not the number of observations
needed to locate the head on an arbitrary snapshot.

## Why the masks are exact

`contact` and `zone_contact` give per-site first-visit deadlines.
For each phase the remaining query set is precisely the union of
the remaining reads and the next live half-strip (`zone_iff`). Starting
at the known 14-dot terminal stencil, `rewind` prepends one read at
a time: remove any later requirement at that site and set it according
to the prepended read. `reads_iff` requires these black points **and**
the whiteness of every other point of the query set, without any
hypothesis on cells outside it. `sufficient_iff` shows that every
point of the query set is essential among pointwise observations
forcing the exact infinite sequence from the fixed pose, even
restricting alternatives to finite-support boards. The finite
cardinality computation in `FuseCard` is by `decide +kernel`.

## Replay

Lean 4.36.0. Build `DialLock` from the phase-decoder packet first,
including its dependencies. Only the last adapter `Fuse104` also
requires `Period104Verified` and `DelayedHighway`. Set
`prior_olean_paths` to the absolute colon-separated paths to these
and their dependencies. The nine local sources are in order in
`FUSE.SHA256SUMS`. In Bash:

```bash
set -euo pipefail
sha256sum -c FUSE.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < FUSE.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 47
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 47 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.

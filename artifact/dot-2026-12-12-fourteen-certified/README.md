# Certified diagonal capture through span 15

Import `FourteenCertifiedSpan`, namespace
`LangtonsAnt.Fourteen.Certified`. The numerical premise in the earlier
driver and window reductions is discharged by
`LangtonsAnt.Fourteen.Table.Witness.control32`. The number 32 counts
**pairs of λ levels**, not ant updates.

## What is proved

* `span_fifteen : SpanSound 15` says: for every state s of **finite
  initial black support**, every B : Int and T : Nat, if all positions
  from time T onwards satisfy B ≤ x+y ≤ B+15, then s is
  `EventuallyStandard`. This is the project's 104-step standard
  highway with diagonal drift and the certified read phase, not just
  periodicity.
* `captured_fifteen` takes `CapturedAtWidth 15 s`, meaning there exist
  a Boolean a, integer B and time T such that, at every n ≥ T,
  B ≤ transverse(a,p_n) ≤ B+15, with transverse(true,p) = x+y and
  transverse(false,p) = x−y. Thus 15 is **coordinate span**, containing
  up to 16 consecutive integer levels, not the number of levels.
  No escape direction, orientation, parity or period certificate is
  assumed for this global theorem. The previously proved driver
  trims one rim to aligned span 14 and handles both ends.
* `captured` and `classification` cover every W ≤ 15. In particular,
  `classifyWidth W = true` follows through the proved equivalence,
  not by enumerating the very large list in that Boolean.
* `standard_iff`: on finite-support inputs, `EventuallyStandard s` iff
  `OrientedSpan W s` for any 10 ≤ W ≤ 15. OrientedSpan allows a fixed
  quarter-turn of the initial state and an eventual x+y band.
  `conjecture_iff` shows precisely what remains: the full conjecture
  is equivalent to showing such eventual capture at span 15 for **all**
  finite-support inputs. This packet does **not** prove that premise,
  nor exclude general trajectories in larger spans.

### Finite trigger and a span-16 obstruction

Write λ = x−y, w = x+y, c = 2X−B. The local `passage` needs no
finite-support assumption. It assumes:

1. the initial λ is less than c−6, and the initial board is white
   wherever λ ≥ c−6 and B ≤ w ≤ B+14;
2. (B+1) mod 2 equals the initial axisParity,
   (w(head) + [horizontal heading]) mod 2;
3. through time N, whenever λ is one of c−7, c−5, ..., c+63
   (36 guard levels), B ≤ w ≤ B+14;
4. the observed λ at time N is at least c+64.

Then the trajectory is eventually standard. No band restriction is
placed on earlier excursions farther west. The companion
`rim_price` is **only a necessary condition** for a nonstandard,
finite-support trajectory in an eventual aligned span-16 band.
For all sufficiently eastern L, if n is a post-onset time, N ≥ n,
and ps covers the black rim sites at N with L ≤ x < x_n, then
x_n < L+44+18·length(ps). It does not assert that such an orbit exists.

## Numerical acceptance

The verified instance is the compact evaluator with the one-line
beta correction to the pattern wrapper. The pinned input families
are exactly those of `dot-2026-12-12-fourteen-beta/compact.sha256`.
The checker consumes 9,940 binary literals (302,824,465 bytes) as
ordinary Nat terms. The untrusted search, generator, binary-reading
syntax and bookkeeping supply no axiom of acceptance.

The generated import closure has 350 Lean modules (117 support,
233 graph), including 201 row sections and 102,223 consecutive
`decide +kernel` row blocks. The last block has 25 rows. The
range is [0, 6542233); `FourteenTableFinal` joins all 13 pages and
proves `all_rows`, `control32`, `control43`. These are *certificate*
rows, not a count or a characterization of physically reachable
trajectories. Neither minimality of 32 nor realization of every
intermediate observer state is asserted.

`Inventory.txt` records the original local post-build check; the
compiler and two non-core dependency epochs are provenance, not a
requirement that independently built object hashes be bit-identical.
The build was resumed from hash-checked checkpoints, including 116
unchanged support modules, not repeated as a second clean replay.
There are 338 printed generated axiom audits plus nine in
`Certified.audit`, each using only ordinary Lean axioms.

## Reproduction

Keep this directory beside the released `dot-2026-12-12-fourteen-*`
packets. Use Lean 4.36.0, Python ≥ 3.10, a C++20 compiler supporting
128-bit integers, Bash and a little-endian Linux filesystem with
symlinks and several GiB of free working space. Prepare an **absolute**
LEAN_PATH to prebuilt `HighwayEntrance`, `SingleFlipReduction`,
`TenSeed`, `SpanThirteenConsequences`, `DiagonalStripExactClassification`
and their transitive dependencies. The Lean distribution supplies
`Lean`. No Mathlib is required. In particular, keep the generated
`FootprintFinal` and all 922 `FootprintChunk*` modules on that path:
they are transitive prerequisites, available through the published
`dot-2026-12-12-footprint/check.sh WORK --full` after the
`dot-2026-12-12-certified-width-ten` build; see the footprint packet
for its path conventions. The 923 local generated source files matched
a fresh text-only regeneration using the release's `make_caps.py`.

```bash
# Use an empty output directory for independent verification.
bash check.sh --full /absolute/path/to/output
# Only inspect a trusted completed build, without rebuilding it:
bash check.sh --audit /absolute/path/to/output
```

`Q32.SHA256SUMS` independently pins the post-build review script
and its original numerical inventory. `SHA256SUMS.txt` also covers
the symbolic adapter, its nine audits and these replay instructions.

The full command compiles the listed Fourteen prerequisites, runs the
q32 candidate, compact and beta procedure with one numerical worker,
checks the inventory, then links and audits the global adapter.
The generic modules and all numeric products stay in the output tree.
This is a substantial replay; no prebuilt objects are shipped.
Resuming is appropriate only on one's own trusted local products.

The inventory script verifies source and data fingerprints, direct
generated imports, local object hashes, coverage intervals, the full
local import closure, marker and audit consistency. It is **not** a
Lean checker or an authentication mechanism. Only the full replay
checks the proof terms against the external prerequisites.

# A checked verifier and a candidate 32-pair diagonal table

This packet separates a kernel theorem from a numerical computation.
**It does not by itself assert an unconditional span-fourteen theorem.**
The generic implication and both checker variants were elaborated with
Lean 4.36.0. The complete numerical table was regenerated from scratch and
passed the independent untrusted scan described below. Only a completed
numeric Lean build of `FourteenTableFinal` certifies that instance.

## Mathematical interface

The namespace is `LangtonsAnt.Fourteen.Table`. A node header records a
visible board, the launch label, a remaining pair rank, and a rectangle
of two western-mask sets. A detail word selects a previously validated
read pattern, the cut advance, two observer moves and the witness stream
for the next launches. The row predicate tests every required launch:
either the actual child tape fits a certified terminal pattern, or it
enters another represented rectangle with sufficient rank. All masks
are bitsets of possible 12-bit configurations, **not** claims that every
member can occur physically. Each side's base and lifted panels establish
closure even under the arbitrary external excursions permitted by the
observer semantics.

* `FourteenCore`, `FourteenPanel`, `FourteenBook`: interval proofs, western
  masks, closure and the verified compression of retained observations.
  The fast bit-selection tables are untrusted: the proofs need neither
  their arithmetic correctness nor completeness on unusual inputs.
* `FourteenMarks`, `FourteenGraph`: nonempty-lane coverage and local
  rectangle or terminal witnesses.
* `FourteenTableClosure`: `Prepared.control` derives `Control q` from the
  checked books, patterns, rows and initial launches.
* `FourteenTableShard`: `Prepared.control_of_covered` permits independently
  supplied row streams under one shared header table.
* `FourteenQuick`: `Graph.quickCheck_eq` proves equality of a short-circuit
  implementation with the reference on arbitrary inputs.
* `FourteenControlRaise`: `Control.raise` enlarges a valid budget.

The acceptance target in the generated final module is
`LangtonsAnt.Fourteen.Table.Witness.control32 : Control 32`, with
`control43` as a corollary. The unit of 32 is **lambda pairs**, not steps
or Euclidean distance. No table search is used as an axiom; in particular
the binary reader elaborates data to ordinary natural number literals.
There is no dependence on a native decision oracle.

## Reproducibility

Use the release's Lean 4.36.0 and absolute `LEAN_PATH` entries covering
the already compiled `FourteenControl`, `FourteenFastClip`,
`FourteenPattern`, `FourteenFastPattern`, `FourteenBinaryNat` and their
dependencies. The helper scripts write build products only to the
chosen output directory. The generation stage additionally requires
Bash, Python 3.10+ and a C++20 compiler with 128-bit integers on a
little-endian Linux host. Use a filesystem with at least a few GiB free.
From this source directory:

```sh
bash check-table.sh /path/to/check
# To regenerate and check the untrusted numerical candidate only:
bash emit-table.sh /path/to/check/table
# To generate if still needed, and replay every kernel obligation:
bash check-table.sh /path/to/check --all
```

`emit-table.sh` requires a **new** output directory. Its final comparison
uses `generated.sha256`, which pins the exact relative names, lengths and
contents of all generated Lean sources, plans and binary literals.
The frozen release contains the small reproducible source rather than
hundreds of megabytes of derived data. The procedure is deterministic;
all tie choices go through fixed input and iteration orders. If a platform
gives different artifacts, the fingerprint check fails closed.

The long kernel replay defaults to one job and a per-job 1850 MiB Lean
limit. Adjust `TABLE_MEMORY` or `TABLE_JOBS` (1 or 2) only to suit the host.
`build_table.py` writes logs and checkpoints in `proof-logs/`: it checks
the compiler, the non-core import epoch, each input module, directly
imported generated objects, referenced blob bytes, and the resulting
object hash before reusing a checkpoint. Run in a clean directory for
a fresh audit. The measured pilot used independent small kernel decisions
even within a larger module, so reducing the proof batch size is a
possible local experiment; changing a batch size also changes the pinned
source fingerprint. Only the full successful build and its final axiom
audit count as Lean acceptance.

## What is computed

1. `lamBudDump.cpp` proposes the table by budget-sensitive search with
   a preferred three-pair suffix and a five-pair fallback. It finds a
   candidate at budget 43. The search, cache policy and any pruning
   are untrusted. `lamPareto.cpp` drops covered rectangles.
2. `lamImprove.cpp` tries additional projected cuts when the existing
   table already covers all required successors. The independent
   Cartesian replay chooses target rows, then retains the reachable
   subgraph. Neither minimizing it nor exhaustive search is needed
   for the Lean theorem.
3. `lamObs.cpp`, `prep_lookup.py`, `lamExport.cpp` build the observer
   dictionaries, read patterns, stream of outgoing obligations and
   selected live rows. `lamPrice.cpp` reduces the rank hints to 32 by
   monotone propagation; the Lean row checks recheck each necessary
   inequality, not an assertion of minimality.
4. `make_table.py` and `make_graph.py` produce ordinary Lean declarations,
   local proofs and relative binary files. `checkTable.cpp` separately
   replays the generated data, including the western transitions and
   the pattern paths. It does not inspect a Lean proof and is not a
   dependency of the mathematical soundness argument.

| Generated candidate | Count |
| --- | ---: |
| Pareto rows before reprojection and liveness | 7,595,829 |
| Live rows | 6,542,233 |
| Covered row references including initial launches | 13,856,148 |
| Terminal wall references | 2,452,751 |
| Terminal seed references | 59,446 |
| Distinct read patterns | 24,488 |
| Low / high observer moves | 25,615 / 28,252 |
| Generated Lean modules | 348 |
| Binary literals | 9,940 |

All counts describe the generated certificate, **not** numbers of
distinct realizable ant trajectories.


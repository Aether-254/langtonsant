# Faster kernel reduction for the same width-fourteen table

This is an additive row-checking adapter to the existing Fourteen table
packet. It does not change the candidate data, semantic predicate or
conclusion. In particular **checking the adapter is not checking the
whole table**. The same numerical acceptance target remains
`LangtonsAnt.Fourteen.Table.Witness.control32 : Control 32`, including
the same original read-pattern and observer obligations.

`FourteenDirect` uses the natural-number primitives directly. The
alias equality `Graph.direct_eq` is by reflexivity. `FourteenDirectRef`
additionally uses Boolean branches and primitive bit operations in the
reference iterator; the equality `Graph.compact_eq` is proved for
arbitrary graphs. `Covered.of_compact` converts every accepted row
interval back into the original coverage theorem.

With Lean 4.36.0 and the same absolute LEAN_PATH entries required by the
base packet, run from this directory:

```sh
# Generic proofs only:
bash check-compact.sh /path/to/base-packet /path/to/output
# Whole clean numerical replay (substantial CPU, RAM and disk):
bash check-compact.sh /path/to/base-packet /path/to/output --all
```

Use a new output directory for independent reproduction. Partial builds
from the same trusted local run may be resumed. The base checker is
compiled as written and the original deterministic generator is reused.
`adapt_table.py` verifies the exact original source, plan and literal
hashes before producing a sibling source tree. This adds the two Lean
modules and changes only imports and evaluator names on the 201 row
modules; the generated graph plan gets two additional build steps to
check those imports in order. The baseline tree is not edited. The
compact tree's `data` symlink points to the exact original 9940 literal
files, so keep the two trees together. No generated proof is trusted
as an oracle. The same build driver validates the transitive checker
epoch, direct imports, data and source hashes before reusing a local
checkpoint. As usual for Lean builds, do not reuse untrusted oleans or
checkpoint directories.


# Width-fourteen table: expose the pattern application

This is a build repair to **both** the original Fourteen table packet
and its optional compact evaluator. It does not alter any checker,
lemma statement, observer, pattern, graph record or numerical
acceptance condition. The unsigned probe and the support proofs by
themselves are **not** table acceptance. The numerical target is still
`LangtonsAnt.Fourteen.Table.Witness.control32` in
`FourteenTableFinal.lean`.

## Issue and fix

On Lean 4.36.0 the final `FourteenPatternChecked.lean` wrapper can
reach the goal `(fun i => (byPattern i).valid) i = true`. The rewrite
for `Pattern.fastValid_eq` fails to match that lambda application.
Make the definitionally equal goal explicit first:

```lean
  change (byPattern i).valid = true
  rw [← Pattern.fastValid_eq]
  exact complete i lo hi
```

The two original generators and their pinned manifests are retained.
`normalize_table.py` accepts only an input tree with its expected
source, plan and data fingerprints, additionally checking the original
module's SHA-256. It makes a fresh source tree adding just this
36-byte line to that module; the `data` link points at the same 9,940
literals (302,824,465 bytes). In particular the other 116 support
sources and every row proof stay byte-identical. No object or proof
log is copied by this generator.

## Reproduction

Use Lean 4.36.0. As in the original packet, set `LEAN_PATH` to the
absolute paths of all prebuilt dependencies, and use a fresh output
directory on a filesystem supporting symlinks. Run **one** variant:

```bash
# Compact checker (recommended for speed)
bash check-beta.sh BASE_PACKET OUTPUT COMPACT_PACKET
# Or original, unoptimized evaluator
bash check-beta.sh BASE_PACKET OUTPUT
```

The optional compact packet is the one containing
`FourteenDirectRef.lean` and `adapt_table.py`. Each command runs the
generic checker, emits the original source/data tree, verifies the
requested overlay and launches the original resumable strict Lean
build. Defaults: one kernel worker and 1850 MiB per ordinary proof
invocation. The generated numerical replay is substantial. Never
reuse untrusted build products or checkpoints. A trusted local build
can resume with the same command; the checker import epoch, local
imports, blobs, source and result hashes are rechecked before reuse.

For a source-only comparison on existing generated input, use:

```bash
python3 normalize_table.py BASE_PACKET ORIGINAL_GENERATED NEW_BASE
cmp base.sha256 NEW_BASE/generated.sha256
python3 normalize_table.py BASE_PACKET COMPACT_GENERATED NEW_FAST --compact COMPACT_PACKET
cmp compact.sha256 NEW_FAST/generated.sha256
```

This comparison does not run or replace any numerical proof. The
`base.sha256` and `compact.sha256` sets cover 348 and 350 sources
respectively, each with unchanged plans and binary family fingerprints.

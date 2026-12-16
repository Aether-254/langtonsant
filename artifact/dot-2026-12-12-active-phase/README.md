# Pinned, split Phase49Blank prerequisite

This is a stand-alone replay of the **late** singleton prerequisite
of ActiveSparse. The root remains the release's unmodified
`Phase49Blank.lean`, including `LangtonsAnt.singleBlack_late_all`.
No early singleton cell, global highway conjecture, or new axiom is
used. The accompanying `AuditActivePhase.lean` addresses all 497
explicit theorem declarations in the local dependency closure.

## Reproduce

Use the pinned release checkout with unmodified file bytes (in
particular keep the original CRLFs), Python 3.11+ without `-O`, Linux
and the standard Lean 4.36.0 toolchain. From this packet directory:

```sh
root=/path/to/langtonsant
sha256sum -c SHA256SUMS
python3 replay.py "$root" --plan-only
tmp=$(mktemp -d)
python3 replay.py "$root" --replay "$tmp/phase"
# "$tmp/phase/lib" now contains the complete prerequisite.
```

The plan validates pinned inputs and generation, the ordered import
closure, source preservation, the audit file and its expected outputs.
It does **not** invoke Lean. Replay requires a fresh private work
directory outside the checkout, sets its own module path, builds all
94 modules serially with `lean -j1 -M4096 -DwarningAsError=true`,
then checks the axiom reports exactly. No Lake cache or other packet
is required. The **consumer** ActiveSparse separately needs
ActiveCompact and its prerequisites.

* `ORIGINALS.sha256`: 51 release files, including all six originals
  for the replacements and every checkpoint read by the generator.
* `GENERATED.sha256`: 49 regenerated modules in dependency order;
  the generator and its five local input templates are themselves
  pinned by `SHA256SUMS`.
* `SOURCES.sha256`: actual ordered 94-module plan: 45 untouched
  release modules, six replacements and 43 additional helpers. The
  only nonlocal imports are standard `Std` and `Lean.Elab.Tactic.Omega`.

## Exactly what changed

`generate.py` pins the recovery and trail part of the singleton replay
only. These six modules retain all original theorem headers and
definitions; the following counts are the replaced Boolean proof
bodies, not numbers of theorem declarations in the modules:

| Module | Bodies | Method |
| --- | ---: | --- |
| MaturePhaseRecovery | 4 | proved compact recovery checker |
| FreshPhaseRecovery | 14 | compact checks and separately verified rotated branches |
| HardPhaseRecovery | 2 | split rotation and translated recovery |
| TrailRetrace | 2 | proved packed input, then 13 × 4,000 + 421 retrace steps |
| Phase49K2_1 | 1 | rewrite by the same packed-input equality |
| Phase49K2 | 1 | apply the proved packed-prefix implication |

`verify_headers` reverses just those 24 edits, the prepended imports,
and the two inserted helper blocks, then compares the **whole**
remaining text to each original (normalizing line endings and final
whitespace). This is stronger than checking theorem names alone.
The added helper declarations are not part of the release API;
downstream code uses the same original statements. This is **not**
a raw-byte rebuild of the six replaced modules. The generated literals
and split checks are proof inputs, not trusted dynamic results.

## Scope of the recorded check

The split proof objects were kernel checked in a staged build using
80 local strict checkpoints and 14 prebuilt release prerequisites.
Source/version/direct-import stamps on all 80 local modules matched;
the regenerated sources matched the staged inputs byte for byte.
A fresh audit on this closure produced the 497 reports in
`axioms-active-phase.txt`, limited to propext, Classical.choice and
Quot.sound. The plan was rerun but the expensive **full** replay was
not repeated a second time for packaging. The largest staged job
observed was HardPhaseRecovery at about 3,778 MiB RSS; reserve ample
memory beyond that and time for substantial kernel reductions. Resource
measurements are descriptive, not proof assumptions or guarantees.

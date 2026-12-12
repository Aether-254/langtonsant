# Lead re-check logs — round-36 accepted bytes (written 2026-12-10 17:5x, round 37)

Why this directory exists, and why it is NOT inside `gate-logs-2026-12-10-round36/`.

The round-36 archive's own logs do not contain a compile of either of the two
modules it records as accepted:

| module | archived log | what it actually is |
| :--- | :--- | :--- |
| `A308CutFreeLOneMinimalRefutation` | 11 lines | a **pre-fix failed** compile: `error: unknown module prefix 'A229WidthParityMaster'` — the lane's `LEAN_PATH` was short, so the file never type-checked |
| `Round146RankUsedPrefixLadder` | **0 bytes** | an empty file; the lane's compile output was never captured |

F9 lane of round 37 found both defects from the bytes. I confirmed them with
`wc -l` / `wc -c`.

The campaign rule is that a missing archive log is **recorded, never
backfilled**, so nothing here is copied into the round-36 directory. These are
the Lead's own gate compiles of the *accepted* bytes (A308 and Round146 each
carry a `LEAD_MICROFIX`, so their md5 differs from the lane's delivery and the
"stable before == after" check is against these bytes). They are placed in a
new, clearly-labelled directory instead.

Logs here were produced by
`bash scripts/gate_one.sh <dir> <File.lean>` → `/usr/local/bin/lean -M1536
-DwarningAsError=true` under the 2-slot flock, at 2026-12-10 ~17:52–17:58.

Measured rows in these logs:

| module | printed rows | axiom-free | `Classical.choice` | `sorryAx` |
| :--- | -: | -: | -: | -: |
| `A308` | 6 | 0 | 0 | 0 |
| `Round146` | 13 | 4 | 0 | 0 |
| `BP150` | 16 | 2 | 0 | 0 |

Round-36's other three accepted modules keep their archived logs, which are
genuine compiles: `CaseI101` 68 rows / 60 axiom-free / 0 choice, `CaseI102`
14 rows / 11 axiom-free / **2 choice**, `BP150` 16 rows / 2 axiom-free.

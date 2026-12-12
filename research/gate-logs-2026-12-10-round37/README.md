# Round-37 gate archive — created 2026-12-10 18:5x by round 38 (freshSession Lead)

This directory did **not exist** when the round-37 record was written. It was created by
round 38 when the archive was needed to close round 37, and the files in it are copies of
`/tmp` gate logs (producer ambiguous — see CORRECTION below), plus the two Lead runs on `Round147`.

**Provenance is part of the verdict** (rule adopted round 38): every log is labelled
`LEAD`, `LANE`, or `AMBIGUOUS`, and a `Σ` may only sum LEAD rows.

**CORRECTION (round 38, after F10 D1):** the four rows I first labelled `LANE` are
re-labelled **AMBIGUOUS**. `scripts/gate_one.sh` writes exactly `/tmp/gate_<Module>.log`,
and every lane brief says `tee /tmp/gate_<File>.log` — the *same* path convention. The
bytes therefore cannot settle who compiled them, and round-37's own prose says
"**Gated by me on the bytes … my own compile in 1 s**" for `BP151` (`CAMPAIGN_STATE:7599`).
On that evidence they are most likely the round-37 Lead's own gate compiles; I asserted
`LANE` without support. The correct state is **AMBIGUOUS**, and the round-38 claim that
"two of eight accepted rows have no Lead compile" is **withdrawn**.

| file | provenance | what it is |
| :--- | :--- | :--- |
| `gate_A310CutFreeEightTwelveRepair.log` | **LEAD** (round 37, 190 s) | accepted bytes, `printed = 134/134`, 0 axiom-free, 0 choice, 0 `sorryAx` |
| `gate_A311CutFreeEightDeficitStructure.log` | AMBIGUOUS | 29/29 rows, 12 axiom-free, 0 choice |
| `gate_BP151VoltageSignCountExact.log` | AMBIGUOUS | 23/23 rows, 2 axiom-free, **12 `Classical.choice`** (unreported in round 37) |
| `gate_CaseI103Family19Band0PerClause.log` | AMBIGUOUS | 56/56 rows, **52 axiom-free**, 0 choice |
| `gate_CaseI104Family17AssemblyObligation.log` | AMBIGUOUS | 15/15 rows, 8 axiom-free, 4 choice |
| `gate_Round148RankUsedCrossWordThresholds.log` | **LEAD** (round 37, 5 s) | 26/26 rows, 18 axiom-free, 0 choice |
| `REJECTED_Round147_memcap100.log` | AMBIGUOUS | 100 × `(kernel) excessive memory consumption detected`, then `maxErrors` stop — the module never type-checked |
| `REJECTED_Round147_lead_timeout420s_empty.log` | **LEAD** (round 38) | **0 bytes**: `lean -M1536 -DwarningAsError=true -DmaxErrors=3` under `timeout 420` produced no output at all, `EXIT=124` |

## `Round147` — REJECTED

`scratch-codex/persist-c/Round147UnicyclicRankOneWindow.lean`, 2,609 lines / 636,455 B,
md5 `ca74da31ce4cbcae707c372fbccb7fec`. Cause: the 1024 length-10 colour sequences were
chunked **32 words per `decide`**, and each `decide` evaluates a 10-step trajectory with
list-built rank. The memory cap is a *product* `(words per decide) × (trajectory length ×
rank work)`: `A309` died at 256 × short, `A310` passed at 64 × short, `Round147` died at
32 × 10 steps. **Nothing in the file is quotable** — it enters no ledger and no `Σ`.

No log here has been edited or backfilled. `REJECTED_Round147_lead_timeout420s_empty.log`
is empty because the run produced nothing; it is kept as evidence, not repaired.

---

## CORRIGENDUM (added round 39, 2026-12-10 20:4x) — two shipped lines in this file are false

This README is deliberately **not rewritten**: the two defective lines stay visible and
are corrected here, so the record shows what a reader would have seen.

1. **`:23` — "`12 Classical.choice` (unreported in round 37)"** — the parenthetical is
   **FALSE and is withdrawn**. Round 37 reported it in bold, by name, with the trace:
   `CAMPAIGN_STATE:7597` ("P4 `BP151` (**23/23, 2 axiom-free, 12 `choice`**)") and
   `:7599` ("**`Classical.choice` = 12**, the highest on any B′-adjacent module …").
   This was round-38 errata **E3**, issued by the Lead against himself; the line it was
   issued against is this one, and until now the withdrawal was never propagated here.
2. **`:26` — "`Round148` … 18 axiom-free"** — true as **printed rows**, false as
   **theorems**. Measured name-by-name against the source and the log in round 39:
   18 zero-axiom rows = **15 theorems + 2 `def : Prop`** (`r148_blank_dominates` at
   `Round148:273`, `r148_cross_word_global_open` at `:373`) **+ 1 `def : State → Nat`**
   (`r148_threshold_def` at `:89`). The correct line is **26 printed rows / 23 theorem
   rows / 15 zero-axiom theorems / 18 zero-axiom rows**. (Round 38 had said 16 theorems;
   that was itself one too high, because `r148_threshold_def` is not a `def : Prop` and
   the audit tool's `def-Props-printed` column counts *any* `def`.)

Also noted for a reader of this directory: `REJECTED_Round147_*` refers to bytes that no
longer exist. `scratch-codex/persist-c/Round147UnicyclicRankOneWindow.lean` was rewritten
after the verdict to **5,282 lines / 723,562 B / md5 `77d2c5844999cdce8da9f0382ead1be4`**
(mtime 19:11), with `#print axioms` growing 268 → 492. The `REJECTED` verdict stands and
the rewritten file is **ungated**; the cell it targets (`N = 10`) is now closed for **all
states** by `Round149RankOneCorridorTenRepair`, so Round147 must not be reused.

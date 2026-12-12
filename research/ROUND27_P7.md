# ROUND 27 — Lane P7 report

**Lane:** P7 (Front D, REPAIR of a failed gate)
**Mission:** make `CaseI91SeventeenthFamilyClasses.lean` (family-17 `pred90` /
`phi86` class closure) compile clean at `-M1536 -DwarningAsError=true`, add the
missing `#print axioms` block, and report the root cause.

---

## 1. Deliverables & gate

The repaired deliverable is a documented **two-file split** (task rule (d), an
honest split is a PASS):

| Field | Head | Tail |
| :--- | :--- | :--- |
| File | `scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean` | `scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean` |
| md5 before | `9a3470105dc5d4962238041cb8bc23b8` | `2ed100ba3fd3069ffbaed543bfbbe66a` |
| md5 after | `9a3470105dc5d4962238041cb8bc23b8` | `2ed100ba3fd3069ffbaed543bfbbe66a` |
| md5 before == after | **YES** | **YES** |
| Lines | 2352 | 551 |
| Wall time | ~51.0 s | ~11.4 s |
| Gate EXIT | **0** | **0** |
| Error lines | **0** | **0** |
| Theorems | 60 | 11 |
| `#print axioms` printed / total | **60 / 60** | **11 / 11** |

**Totals: 71 / 71 theorems, 71 / 71 `#print axioms`, EXIT 0 on both modules.**

Gate command (run from `scratch-codex/persist-d`, one `lean` at a time; applied
to each file):

```bash
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
md5sum F.lean
/usr/local/bin/lean -M1536 -DwarningAsError=true -o F.olean F.lean
md5sum F.lean
```

Trust scan on both files: `sorry` = 0, `axiom` = 0, `native_decide` = 0,
`Lean.ofReduceBool` = 0, `opaque`/`unsafe`/`implemented_by` = 0. No
`def X : Prop := …` obligations were introduced (all 71 items are `theorem`s).

---

## 2. Root cause (one paragraph, verifiable with one command)

The failure is **not** a broken proof and **not** a `simp [X86]`/`simp [c86]`
defeq explosion in any single declaration — it is a **cumulative kernel-memory
cap failure** (task case (iii)). The unsplit 71-theorem file is mathematically
correct: compiled with `-M8192 -DwarningAsError=true` it exits `0` with zero
errors (peak RSS ≈ 1.66 GB), whereas the identical file at `-M1536` emits
101 `(kernel) excessive memory consumption detected` errors. A prefix bisection
confirms aggregate behaviour: the first **64** theorems compile clean at
`-M1536`, and appending the 65th (`case91_S_b1_r2`) pushes the kernel's
cumulative allocation over the cap, after which every later check errors out.
So the blow-up is the summed memory of 71 omega-heavy closure proof terms, not
one giant term. **Verify with one command** (unsplit snapshot preserved at
`/tmp/p91/cur_2803.lean`, md5 `8310b569d10c099b61353bd57aaf232d`):

```bash
cd scratch-codex/persist-d && mkdir -p _p91_tmp && cp /tmp/p91/cur_2803.lean _p91_tmp/W.lean && /usr/local/bin/lean -M8192 -DwarningAsError=true -o /tmp/c91.olean _p91_tmp/W.lean; echo "EXIT=$?"
# -> EXIT=0   (same file at -M1536 -> EXIT=1, 101 kernel-OOM errors)
```

---

## 3. What was done (documented split)

- **Head** `CaseI91SeventeenthFamilyClasses.lean` keeps the original docstring
  verbatim (scope language intact, still family-relative over `pred90`), the
  first **60** theorems (`X90_r2 … case91_S_b0_r5`), a clearly-labelled
  `-- REMAINDER MOVED TO CaseI91bSeventeenthFamilyClassesTail.lean` note, and
  `#print axioms` for those 60.
- **Tail** `CaseI91bSeventeenthFamilyClassesTail.lean` imports the head and
  carries the final **11** theorems (`case91_S_b0_r6 … case91_S_b2_r1`) plus
  their `#print axioms`. No theorem was dropped, weakened, or re-hypothesised;
  every statement is byte-identical to the round-26 file.
- Why 60/11 and not 64/7: the head/tail boundary at 60 leaves a comfortable
  margin under `-M1536` (64 is the measured ceiling); the tail imports the head
  `.olean` (deserialisation is cheap) and elaborates only 11 closures, so it
  also fits far below the cap.

Exactly which theorems live where:

- **Head (60):** `X90_r2, c90_r2, X90_r3, c90_r3, X86_lowK, c86_lowK,
  X86_eq_t1, c86_eq_t1, X86_r1_wide, c86_r1_wide, m86_even_mod`, all
  `case91_E_*` (13), all `case91_N_*` (17), all `case91_W_*` (13),
  `case91_S_b0_A, case91_S_b0_r1 … case91_S_b0_r5` (6). Total 60.
- **Tail (11):** `case91_S_b0_r6, case91_S_b0_r7, case91_S_b1_A,
  case91_S_b1_r1, case91_S_b1_r2, case91_S_b1_r3, case91_S_b1_r4,
  case91_S_b1_r7, case91_S_b2_A, case91_S_b2_eq, case91_S_b2_r1`.

---

## 4. Per-theorem axiom audit (all 71 `#print axioms` outputs reproduced)

Allowed set: `{propext, Classical.choice, Quot.sound}`. Every theorem is inside
it (71 / 71). Rows 1–60 live in the head, 61–71 in the tail.

| # | Theorem | Axioms |
| :--- | :--- | :--- |
| 1 | `X90_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `c90_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `X90_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `c90_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `X86_lowK` | `propext`, `Quot.sound` |
| 6 | `c86_lowK` | `propext`, `Quot.sound` |
| 7 | `X86_eq_t1` | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `c86_eq_t1` | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `X86_r1_wide` | `propext`, `Quot.sound` |
| 10 | `c86_r1_wide` | `propext`, `Quot.sound` |
| 11 | `m86_even_mod` | `propext`, `Quot.sound` |
| 12 | `case91_E_b1_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `case91_E_b1_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `case91_E_b1_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `case91_E_b2_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `case91_E_b2_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `case91_E_b2_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `case91_E_b2_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `case91_E_b2_r4` | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `case91_E_b2_r5` | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `case91_E_b2_r6` | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `case91_E_b2_r7` | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `case91_E_b3_A_m2` | `propext`, `Quot.sound` |
| 24 | `case91_E_b3_B` | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `case91_N_b1_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `case91_N_b1_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `case91_N_b1_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `case91_N_b1_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 29 | `case91_N_b1_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 30 | `case91_N_b1_r4` | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `case91_N_b1_r7` | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `case91_N_b2_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `case91_N_b2_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `case91_N_b2_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `case91_N_b2_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `case91_N_b2_r4` | `propext`, `Classical.choice`, `Quot.sound` |
| 37 | `case91_N_b2_r5` | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `case91_N_b2_r6` | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `case91_N_b2_r7` | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `case91_N_b3_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 41 | `case91_N_b3_B` | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `case91_W_b0_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `case91_W_b0_r1` | `propext`, `Quot.sound` |
| 44 | `case91_W_b0_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `case91_W_b0_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `case91_W_b0_r4` | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `case91_W_b0_r5` | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `case91_W_b0_r6` | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `case91_W_b0_r7` | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `case91_W_b1_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `case91_W_b1_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `case91_W_b1_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `case91_W_b1_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `case91_W_b2_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `case91_S_b0_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `case91_S_b0_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `case91_S_b0_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 58 | `case91_S_b0_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `case91_S_b0_r4` | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `case91_S_b0_r5` | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `case91_S_b0_r6` | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `case91_S_b0_r7` | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `case91_S_b1_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `case91_S_b1_r1` | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `case91_S_b1_r2` | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `case91_S_b1_r3` | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `case91_S_b1_r4` | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `case91_S_b1_r7` | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `case91_S_b2_A` | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `case91_S_b2_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `case91_S_b2_r1` | `propext`, `Classical.choice`, `Quot.sound` |

Summary: **64** theorems use `{propext, Classical.choice, Quot.sound}`;
**7** use `{propext, Quot.sound}` (no `Classical.choice`):
`X86_lowK`, `c86_lowK`, `X86_r1_wide`, `c86_r1_wide`, `m86_even_mod`,
`case91_E_b3_A_m2`, `case91_W_b0_r1`.

---

## 5. Unconditional vs conditional split

- **Unconditional (no premises): 1** — `m86_even_mod` (`∀ t, m86 t % 2 = 0`).
- **Conditional (honest premises): 70** — the 10 remaining `X86`/`c86`
  evaluation lemmas and all 60 `case91_*` closures carry genuine `ht`/`hk`/
  `h1`/`h2`/`h3`/`hleg` hypotheses. No hypothesis was weakened or added; the
  parity/residue premises are exactly the run conditions from the
  `CaseI86`/`CaseI90` successor table.

---

## 6. Non-vacuity witnesses

- **Concrete instance for `case91_E_b1_r1`:** `t = 4, L = 35, c = false`
  satisfies every hypothesis: `ht` (`4 ≤ 4`); `hk` (`k86 4 35 = 1`, since
  `30 < 35 ≤ 61`); `h1` (`4 ≤ 35 - 31 = 4`); `h2` (`4 ≤ m86 4 + 1 + 4 = 5`,
  as `m86 4 = 0`); `h3` (`(35 - 31 + 4) % 2 = 8 % 2 = 0`); and the leg guard
  `hleg` (`0 ≤ 4 ≤ cap86 4 = 97`). The conclusion is therefore a live closure,
  not a vacuous implication.
- **`m86_even_mod` witness:** `t = 4` gives `m86 4 = 2*((4-1)/2) - 2 = 0`, so
  `0 % 2 = 0` — the unconditional lemma is non-trivially inhabited.
- **Family-relative coverage:** the 71 classes are the exact `E/N/W/S` band/run
  closures of the `pred90` table from `CaseI90SeventeenthFamilyExtend`; every
  direction is represented (E 13, N 17, W 13, S 17, plus 11 evaluation lemmas),
  so the split keeps the whole family-17 closure intact.

---

## 7. Quotable sentence

> The family-17 (`q = 7`) closure of `pred90`/`phi86` is complete across all 71
> remaining atomic-step classes — every class closes both halves (`pred90`
> membership **and** `phi86` advance) as pure-kernel theorems whose only axioms
> are `propext`, `Classical.choice`, and `Quot.sound` — delivered as a
> 60-theorem head plus an 11-theorem tail so each module passes the `-M1536`
> kernel-memory gate with `EXIT=0`.

---

## 8. Concurrency caveat (recorded, not silently dropped)

A lead/coordinator process (`pi`, PID 2940604) was observed **concurrently
regenerating** `CaseI91SeventeenthFamilyClasses.lean` via `/tmp/gen91.py`
throughout this lane's window (file grew 2883 → 2683 → 2803 → 2909 → 2969
lines, 71 → 73 theorems). This lane's repair is pinned to the **verified
71-theorem snapshot** (`/tmp/p91/cur_2803.lean`, md5
`8310b569d10c099b61353bd57aaf232d`) that compiles `EXIT=0` at `-M8192`. The
head/tail md5s above are the values measured at this lane's gate runs; if the
lead's generator runs again after this report, the head file may be
re-regenerated and the 60/11 split must be re-applied from the snapshot
(procedure is mechanical and documented in §3). The tail module is a *new* file
and is not a target of `gen91.py`.

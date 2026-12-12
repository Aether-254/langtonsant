# ROUND 21 MANIFEST — the seven-module hard gate, its hashes, and its limits

**Generated:** 2026-12-09 (manifest written after a full reproduction run at `2026-12-09T14:17:19Z`)
**Driver:** `scripts/reproduce_round21.sh` (this directory's parent, run from the repo root)
**Reproduction verdict:** `TALLY: 7 PASS / 0 FAIL (of 7 modules)` — exit status **0**
**Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
**Compiler entry point:** `/usr/local/bin/lean` — the **2-slot `flock` wrapper**. The real binary
`/root/lean-4.36.0-linux/bin/lean` is never invoked directly by the driver, and the driver refuses to
run if `/usr/local/bin/lean` ever resolves to that path.

This file is the reproducibility record for the round-21 gate. It exists so that a reader can
(a) re-run the gate from a clean shell with one command, (b) check every module's bytes, and
(c) see, in the same place, exactly what the gate does **not** establish.

---

## 1. How to reproduce

```bash
cd /root/langtonsant
scripts/reproduce_round21.sh            # full gate, ~2 min, exit 0 iff 7/7 PASS
scripts/reproduce_round21.sh --dry-run  # print the plan + hashes, compile nothing
```

The driver is self-contained bash (`set -euo pipefail`) and needs only coreutils + `grep`. It sets

```
LEAN_PATH=/root/langtonsant/.lake/build/lib/lean:\
/root/langtonsant/scratch-codex/audit-v21/build:\
/root/langtonsant/scratch-codex/persist-a-width:\
/root/langtonsant/scratch-codex/persist-b:\
/root/langtonsant/scratch-codex/persist-bprime:\
/root/langtonsant/scratch-codex/persist-c:\
/root/langtonsant/scratch-codex/persist-d
```

— **exactly seven entries, in this order**, the same seven the round-21 Lead gate used
(`scripts/gate_one.sh`). It writes **only** into the new directory `research/gate-logs-REPRO/`:

| path | content |
| :--- | :--- |
| `research/gate-logs-REPRO/<Module>.olean.log` | one compiler log per module (stdout+stderr) |
| `research/gate-logs-REPRO/olean/<Module>.olean` | one freshly built `.olean` per module |
| `research/gate-logs-REPRO/summary.tsv` | the machine-readable tally (table in §2 is generated from it) |

The in-tree `.olean`s of the seven modules are **not** overwritten: `-o` is pointed at
`research/gate-logs-REPRO/olean/`, so reproduction never mutates a pre-existing file.

### Hard guards (evaluated before any compilation)

| guard | behaviour |
| :--- | :--- |
| `SingleBlackEarly` / `SingleBlackFull` named in any argument (or in the frozen list) | `REFUSED`, **exit 97** — never compiled here (1–2 GiB kernel check each; use `scripts/build_cells.py`) |
| any argument containing `lake` | `REFUSED`, **exit 97** — `lake build` is never run by this driver |
| an unknown argument | `REFUSED`, **exit 97** |
| `LEAN_PATH` entry missing, or `.lake/build/lib/lean/LangtonsAnt.olean` missing | `ERROR`, **exit 98** (not the round-21 environment) |
| `/usr/local/bin/lean` resolving to `/root/lean-*/bin/lean` | `ERROR`, **exit 98** (ungated binary; the 2-slot memory gate would be bypassed) |

### Pass criteria (per module, all five must hold)

1. the `lean` compile exits `0`;
2. `grep -c sorryAx <log>` = **0**;
3. `grep -c Lean.ofReduceBool <log>` = **0**;
4. `grep -c 'excessive memory' <log>` = **0**;
5. `grep -c error <log>` = **0**.

The driver additionally prints, and records in `summary.tsv`, the `#print axioms` target count and
the number of axiom result lines actually emitted; those two numbers are equal for all seven modules
(§2), so no `#print axioms` target silently failed to print.

---

## 2. The seven modules (authoritative table)

Paths are **absolute**; hashes are `sha256sum` of the `.lean` source **as gated in the run below**;
`#print axioms` counts **commands in command position** (`^\s*#print axioms`), not the same words
inside the modules' prose headers (a naive `grep '#print axioms'` over-counts `Round132` by 1,
`BP141` by 1 and `B141` by 1 — the driver counts command position only); "axiom-free" is
`grep -c 'does not depend on any axioms'` in that module's log; wall time is the driver's own
`date +%s%N` measurement of the single `lean` invocation.

| # | module | absolute path | lines | bytes | SHA-256 | `#print axioms` targets | axiom results emitted | axiom-free | wall (s) | exact gate command |
| :-: | :--- | :--- | --: | --: | :--- | --: | --: | --: | --: | :--- |
| 1 | `Round132RankWindowThreeGate` | `/root/langtonsant/scratch-codex/persist-c/Round132RankWindowThreeGate.lean` | 290 | 13508 | `9538a9f32b293e757a69fcf21723ff58e60e9caa10d4928c69191c62d673358f` | 24 | 24 | 14 | 7 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/Round132RankWindowThreeGate.olean scratch-codex/persist-c/Round132RankWindowThreeGate.lean` |
| 2 | `BP141EvenAttainmentWordProbe` | `/root/langtonsant/scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean` | 267 | 11858 | `6321ce43cae4b0be942a147c5703b7b39099294fef77fa749e304a97823250aa` | 10 | 10 | 1 | 62 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/BP141EvenAttainmentWordProbe.olean scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean` |
| 3 | `S81LayerTablePeriodLowerBound` | `/root/langtonsant/scratch-codex/persist-b/S81LayerTablePeriodLowerBound.lean` | 307 | 14523 | `d067f105163a2f8e42b256a70241a130840a658c7c8f51dc68f03cd5f51e2873` | 10 | 10 | 1 | 6 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/S81LayerTablePeriodLowerBound.olean scratch-codex/persist-b/S81LayerTablePeriodLowerBound.lean` |
| 4 | `A288WidthTenObstructionStructure` | `/root/langtonsant/scratch-codex/persist-a-width/A288WidthTenObstructionStructure.lean` | 342 | 15059 | `6881a8e09d6fe337b37448b081e08abc1c798e4fa0f2a0e696686eb695eac5aa` | 12 | 12 | 1 | 1 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/A288WidthTenObstructionStructure.olean scratch-codex/persist-a-width/A288WidthTenObstructionStructure.lean` |
| 5 | `B141PortVoltageLowerBoundMaster` | `/root/langtonsant/scratch-codex/persist-bprime/B141PortVoltageLowerBoundMaster.lean` | 356 | 17140 | `fcc5dfc6aeba3766ed9555f8cacec0be5bf4cd6f841e4713099ed12a2ef48b03` | 13 | 13 | 1 | 2 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/B141PortVoltageLowerBoundMaster.olean scratch-codex/persist-bprime/B141PortVoltageLowerBoundMaster.lean` |
| 6 | `CaseI82Fam14EastBandClosure` | `/root/langtonsant/scratch-codex/persist-d/CaseI82Fam14EastBandClosure.lean` | 929 | 47832 | `0bc2050222d28b47ce5510517e558cebd88e79d5f02a6c182abcd51622fa9c22` | 8 | 8 | 2 | 36 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/CaseI82Fam14EastBandClosure.olean scratch-codex/persist-d/CaseI82Fam14EastBandClosure.lean` |
| 7 | `Structural98UpperR9BandClassification` | `/root/langtonsant/scratch-codex/persist-d/Structural98UpperR9BandClassification.lean` | 353 | 15520 | `3b25f0d55c17f125e88c9c3c7fd6e6a655646003f77a1623ca7296ff30dabf04` | 19 | 19 | 7 | 1 | `/usr/local/bin/lean -M1536 -DwarningAsError=true -o research/gate-logs-REPRO/olean/Structural98UpperR9BandClassification.olean scratch-codex/persist-d/Structural98UpperR9BandClassification.lean` |
| | **totals** | | **2844** | **135440** | | **96** | **96** | **27** | **115** | |

Verdict column, for all seven rows: **PASS** — compile exit `0`, and
`sorryAx = 0`, `Lean.ofReduceBool = 0`, `excessive memory = 0`, `error = 0` in every log.

Note on wall time: it is a **measurement, not a module property**. These seven compiles ran
concurrently with nine other swarm lanes through the 2-slot `flock` gate, so the numbers move by
tens of seconds run to run (e.g. `BP141` measured 41 s in the round-21 Lead gate, 47 s and 62 s in
two reproduction runs; `Structural98` measured 2 s, 26 s and 1 s). The round-21 Lead logs
(`research/gate-logs-2026-12-09-round21/*.olean.log`) recorded
`Round132 2 s / BP141 41 s / S81 17 s / A288 0 s / B141 1 s / CaseI82 13 s / Structural98 2 s`.
Nothing in the gate depends on wall time.

Note on agreement with the round-21 logs: the per-module **axiom-free** counts reproduced here
(`14, 1, 1, 1, 1, 2, 7`) are **identical** to those recorded in
`research/gate-logs-2026-12-09-round21/*.olean.log` (`14, 1, 1, 1, 1, 2, 7`), and the axiom result
lines reproduced here are one-for-one with the round-21 logs (24/10/10/12/13/8/19). No module's
verdict disagreed with a PASS.

### Verifying the hashes independently

```bash
cd /root/langtonsant
sha256sum scratch-codex/persist-c/Round132RankWindowThreeGate.lean \
          scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean \
          scratch-codex/persist-b/S81LayerTablePeriodLowerBound.lean \
          scratch-codex/persist-a-width/A288WidthTenObstructionStructure.lean \
          scratch-codex/persist-bprime/B141PortVoltageLowerBoundMaster.lean \
          scratch-codex/persist-d/CaseI82Fam14EastBandClosure.lean \
          scratch-codex/persist-d/Structural98UpperR9BandClassification.lean
```

`wc -lc` on the same seven files must reproduce `290/13508`, `267/11858`, `307/14523`,
`342/15059`, `356/17140`, `929/47832`, `353/15520`.

---

## 3. What PASS actually asserts

For each of the seven modules: the source compiles from a clean `LEAN_PATH` at `-M1536` with
`-DwarningAsError=true`, and its compiler log contains **none** of the four forbidden tokens
(`sorryAx`, `Lean.ofReduceBool`, `excessive memory`, `error`). Together with the 96 `#print axioms`
targets whose results were all emitted, that means: no `sorry`, no native-code escape hatch, no
memory-cap abort, and a fully printed axiom base for every public theorem the modules chose to
target.

The axiom sets actually printed are subsets of `{propext, Classical.choice, Quot.sound}` — i.e.
Lean's standard classical base. `propext`, `Classical.choice` and `Quot.sound` are **used and
declared**, not eliminated; "axiom-free" below counts theorems that print *no* axioms at all
(27 of the 96 targets), not theorems proved without the standard base.

---

## What a reader must NOT conclude

**(a) No trajectory-level or universal claim is made by any of these 7.**
Every one of the seven is a statement about **words, ports, voltages, closed blocks, rank
intervals, band residue classes or case predicates** — combinatorial or algebraic objects — or
about a **finite** window. Not one of them asserts anything about the ant's trajectory for all
initial states, and not one of them is a universal highway / escape / periodicity theorem:

- `Round132` is an **exact finite window** on `rUsedUpTo ≤ 3` — the interval `[8, 22]` on the real
  board `tbBoard`, one `decide` leaf on the closed numeral `rUsedUpTo tbBoard r132_hi = 3`; its own
  header says "finite window only, no universal cap". The separate `N ∈ [8, 40]` range belongs to
  Round 131's rank-interval enumeration, not to this theorem.
- `BP141` / `B141` are **word-level** statements (`ConsistentWord P w`, `wordDrift P w = diagDrift m`)
  about a tail-slack/port-voltage functional; the word is a hypothesis, not a constructed trajectory.
- `S81` bounds the layer-table period of **diagonal highway words**; the "all-word" quantifier ranges
  over words, not over ant runs.
- `A288` is explicitly *"a closed-block combinatorial fact … nothing here is a claim about the ant's
  trajectory; no spatial (rank-order) feasibility and no asymptotic highway statement is
  formalised"*, and its `n = 10` results are obstructions **of the chosen parametric witness family**.
- `CaseI82` closes 13 offset classes of a reachable-state predicate (`pred81`).
- `Structural98` is *"band classification only; no trajectory/universal claim"*; its only
  trajectory-level theorem is the inherited Structural58 base bound.

A PASS on this gate is therefore **not** evidence for any open global conjecture, and the fact that
these seven are "the round-21 modules" must not be read as "round 21 closed the trajectory theory".

**(b) `CaseI82Fam14EastBandClosure` is a declared PARTIAL (13 of 54 classes), and the `q = 5` object
it works on is the FIFTEENTH Case I family, not the fourteenth.**
The file closes only the **13 EAST-band classes** of `pred81` (13 E + 14 N + 13 W + 14 S = 54); it
does **not** prove `caseI81_fam14_step`, nor the excess law. Separately, the repo contains a
**known mislabel**: the ladder rule is `(a,b) = (c·t−1, (c−1)·t−1)` with `c = n − 8`, so
`c = 5 → n = 13` and the `q = 5` object `(a,b) = (7t−1, 6t−1)` is the **15th** family, while the
genuine 14th (q = 4) is `(6t−1, 5t−1)` in `CaseI80Fam14Prefix` + `CaseI80Fam14Cases`. The `Fam14`
identifier is retained in file names and namespace **only to avoid breaking imports**; reading
"Fam14" as "the fourteenth family" is the mislabel this repository is known to contain.
Do **not** conclude from this manifest that the `q = 5` family is unfinished *by the project*: the
complete `q = 5` closure (56/56 atomic classes) lives in a **different** artefact,
`scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean` (the 22:07 rewrite), which is **not one
of the seven modules here** and is therefore **not** covered by this reproduction. Two same-named
`CaseI82…ClosureCaseSplit` artefacts exist (one quarantined, one passing) — always cite **mtime**,
never the name. No claim in this manifest extends to that file.

**(c) `BP141` realises the OFF-midpoint even class only; the midpoint class remains OPEN.**
`BP141` gives an explicit `Nat → Bool` word attaining the even/`c+N`-even **off-midpoint** minimum
(`slack = 2`), i.e. `BP139`'s off-midpoint bound is sharp. It does **not** realise the attaining
**midpoint** (`slack = 0`) class: the module proves `even_midpoint_open_or_refuted`, a disjunction,
and `even_midpoint_abstract_realised`, which is only the *abstract* (word-existence-posited) version.
So: no certified word and no certified impossibility for the even midpoint class. Reading
`BP141`'s PASS as "the even case is complete" would be wrong; one of the two even residue classes
is settled and one is untouched.

**(d) `Structural98` bundles 4 bands, and its depth statement is the WEAKER Structural58 bound, not
the measured excess.**
The `r = 9` upper half is classified into the four residue classes `b mod 18 ∈ {5,6,7,8}`
(`b ∈ {5,6,7,8}` under `b < 9 < 2b`), with only **two** cap shapes and **one empty class**
(`b = 6`, killed by `Int.gcd 9 6 = 3` — no coprime members). The trajectory-level theorem proved
here is the **inherited Structural58 base bound** `2a + (2b − 9) ≤ H`; the module's own header says
it "is weaker than the measured exact excess". The exact excesses `m98 5 = 3`, `m98 7 = 5`,
`m98 8 = 7` are **defined from a BFS measurement** (`case2_lower_half_probe.py`, read-only) and are
explicitly *not* claimed as depth theorems in this file. So a PASS here does **not** certify the
excess numbers `3 / 5 / 7`; it certifies a classification plus a weaker bound. "Four bands" also
means the file's name understates its scope: it is one classification lemma covering four residue
classes, two cap shapes and one gcd emptiness proof — not a single band.

**(e) Nothing here is published, and the only quotable aggregate remains
`v2.4 = 343 modules / 224,231 lines / 9,121 theorems / 2,060 axiom-free`.**
These seven modules are **outside** the v2.4 audit snapshot (`scratch-codex/audit-v24/`, generated
`2026-12-09T20:17:14`); they must not be added to any v2.4 total, and their line/theorem counts
(2844 lines, 96 `#print axioms` targets) must never be arithmetically folded into
`343 / 224,231 / 9,121 / 2,060`. No preprint, no submission, no venue, no priority claim attaches to
this manifest: it records a *reproduction of a gate*, not a publication. If a single aggregate number
is ever quoted from this repository, it is **v2.4 = `343 / 224,231 / 9,121 / 2,060`** and nothing
derived from the seven modules above.

### One further limit, stated plainly

The `error = 0` criterion is a log grep and the gate is a compile gate: it establishes
*kernel-checked compilation plus a printed axiom base* for the targets each module declared itself.
It does **not** establish (i) that each module declares a `#print axioms` target for **every**
public theorem — coverage is the v2.4 audit's job, and these seven are outside it; (ii) anything
about `SingleBlackEarly` / `SingleBlackFull`, which this driver refuses to build; (iii) anything
about the quarantined same-named `CaseI82` artefacts. The reproduction is exactly as strong as the
five pass criteria in §1 and no stronger.

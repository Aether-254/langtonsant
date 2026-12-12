LANE=F8 FILE=scripts/gate_round28.py

# ROUND 28 — lane F8: one gate that makes audit classes 4 and 8 structurally impossible

**Object.** `scripts/gate_round28.py`, a stdlib-only Python 3 gate. **Motivation.**
`research/AUDIT_ROUND27.md` §3.4 and §3.8 found two defect classes that the campaign's
gates could not catch, and named the fix for each. This lane implements those fixes as
*forced* behaviour, then runs the result on the five round-27 modules that exist on disk.

**Files written, and only these:** `scripts/gate_round28.py` (1 255 lines, md5
`5ff1f7939e9a5ba706a8b3e1571c4aea`), `research/GATE_TOOL_ROUND28.md` (this file), and the
archive directory `research/gate-logs-2026-12-10-round28/` which the script creates and
owns. No `.lean` file opened for writing, no `lake build`, no network, no `pkill`. The five
sources still carry their round-27 mtimes (`03:01`–`03:05`) and their `md5_before` equals
`md5_after` in every row below.

---

## 1. Run it

```bash
cd /root/langtonsant
python3 scripts/gate_round28.py                 # the five round-27 modules (20.3 s measured)
python3 scripts/gate_round28.py --selftest      # 28 controls, no Lean compile
python3 scripts/gate_round28.py --reaudit research/gate-logs-2026-12-09-round26
python3 scripts/gate_round28.py --reaudit research/gate-logs-2026-12-10-round28
python3 scripts/gate_round28.py <module.lean>... --archive /tmp/elsewhere
```

`LEAN_PATH` is set **inside** the script to the campaign's standard value
(`.lake/build/lib/lean` + `scratch-codex/audit-v21/build` + the five `persist-*` dirs), and
each compile runs under the existing 2-slot wrapper `/usr/local/bin/lean` with
`-M1536 -DwarningAsError=true -o <Name>.olean`. The `.olean` and the log are written **into
the archive**, never into the source directory.

**Measured exit code: `1`** — not a bug: 2 of 5 modules are `PASS_PARTIAL` (§3). Exit is 0
only when every module is `PASS` *and* all 28 self-tests pass.

---

## 2. The measured `INDEX.tsv` (this is the file on disk, not a paraphrase)

```
#file	md5_before	md5_after	exit	errors	printed/total	sorryAx	verdict
scratch-codex/persist-b/S95SeamLayerPhaseCountExact.lean	6e2b6452070cd3e093a65ee57253708d	6e2b6452070cd3e093a65ee57253708d	0	0	14/14	0	GATE_VERDICT=PASS
scratch-codex/persist-bprime/B149PvUpToWordDescent.lean	5a54e85c7395fa91d330aeaa227f3158	5a54e85c7395fa91d330aeaa227f3158	0	0	8/8	0	GATE_VERDICT=PASS
scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean	2ed100ba3fd3069ffbaed543bfbbe66a	2ed100ba3fd3069ffbaed543bfbbe66a	0	0	11/11	0	GATE_VERDICT=PASS
scratch-codex/persist-c/Round137RankUsedWordDescent.lean	66452e22880f88e1fc7727c02be25352	66452e22880f88e1fc7727c02be25352	0	0	15/15	0	GATE_VERDICT=PASS_PARTIAL
scratch-codex/persist-a-width/A294BlockAppendCertificate.lean	1b69dcd94cd3bf7b6be63d125cdf59db	1b69dcd94cd3bf7b6be63d125cdf59db	0	0	22/22	0	GATE_VERDICT=PASS_PARTIAL
```

`printed/total` is **theorem-only** (`theorem`+`lemma`, private ones included). The
`def : Prop` obligations are in their own columns in each `.summary`, never in this ratio.

`INDEX.tsv` and `INDEX.LANE-F8.tsv` are byte-identical, and both were re-generated on a
second run byte-identically (`diff` empty). The per-module `.summary` files differ between
runs only on the `wall_monotonic=` line. Reproduce:

```bash
cp research/gate-logs-2026-12-10-round28/INDEX.tsv /tmp/i1.tsv
python3 scripts/gate_round28.py >/dev/null
diff /tmp/i1.tsv research/gate-logs-2026-12-10-round28/INDEX.tsv && echo IDENTICAL   # IDENTICAL
```

---

## 3. Per-module detail as measured (all five: `EXIT=0`, 0 errors, 0 warnings, 0 cap hits, `SORRYAX_IN_LOG=0`, md5 stable)

| module | lines | thm printed | `def:Prop` printed | prints parsed=distinct=rows | unprinted | axiom-free rows | wall | verdict |
| :--- | --: | :-: | :-: | :-: | :-- | --: | --: | :--- |
| `S95SeamLayerPhaseCountExact` | 309 | 14/14 | 1/1 | 15/15/15 | 0 | 3/15 | 6.58 s | **PASS** |
| `B149PvUpToWordDescent` | 178 | 8/8 | 0/0 | 8/8/8 | 0 | 0/8 | 3.23 s | **PASS** |
| `CaseI91bSeventeenthFamilyClassesTail` | 551 | 11/11 | 0/0 | 11/11/11 | 0 | 0/11 | 8.39 s | **PASS** |
| `Round137RankUsedWordDescent` | 416 | 15/15 | **0/2** | 15/15/15 | 2 | 3/15 | 1.12 s | **PASS_PARTIAL** |
| `A294BlockAppendCertificate` | 344 | 22/22 | **0/1** | 22/22/22 | 1 | 3/22 | 0.97 s | **PASS_PARTIAL** |

71 axiom rows in total (8+11+15+15+22), 9 of them `does not depend on any axioms`, **0
containing `sorryAx`**; the 62 non-empty sets are `[propext]` or `[propext, Classical.choice,
Quot.sound]`. All five files are pure LF, no BOM, no unresolved print target, no stray row, no
unterminated row (therefore no `note=` lines at all in those five summaries).

**Why two are `PASS_PARTIAL` and not `PASS`** — this is the class-2 defect, made visible:

* `Round137` declares `r137_rank_one_envelope_unconditional_open` and
  `r137_unicyclic_revisit_le_one_open` as `def … : Prop` and prints **neither**; 15/15
  theorems are printed. Theorem coverage is perfect and the two open obligations have no
  axiom row.
* `A294` declares `NoCutBelow (M : Nat) (B : Block) : Prop` and prints neither it nor
  anything about it; 22/22 theorems printed.

Round 27 recorded both of these modules as `UNVERIFIED` (no `.summary` at all). They are now
gated: both **compile** (`EXIT=0`, 0 errors, 0 cap hits) — `A294.concatAll_append`, which was
`[propext, sorryAx]` at 03:00 on round 27, is now `[propext]`, and Round137's five
`sorryAx` rows are gone. What remains unbacked is exactly the open `def : Prop` obligation,
which no theorem-level ratio is allowed to absorb.

`S95SeamLayerPhaseCountExact` is the cleanest of the five: it prints its
`s95_seam_unconditional_open : Prop` as well, so every declaration in the obligation set has
an axiom row, and it earns a plain `PASS`.

---

## 4. Which audit class each check now makes *impossible*

| audit class (`AUDIT_ROUND27.md`) | round-27 instance | the check in `gate_round28.py` | the verdict it can no longer produce |
| :--- | :--- | :--- | :--- |
| **8** — a gate row carrying `sorryAx` after error recovery | `A294` 1 row @03:00, `Round137` 5 rows @03:03 | `SORRYAX_IN_LOG` greps the **LOG** (never the source), lists the offending declaration names, and is an unconditional `FAIL` | `PASS` / `PASS_PARTIAL` / `UNVERIFIED` |
| **4** — `.summary` with no `EXIT=` (gate never finished) | `A294`, `B149`, `Round137`, `S93` | every run writes an anchored `EXIT=<n>` line; `read_summary()` requires it; `--reaudit` reports `REJECTED_NO_EXIT` and exits 1 | `PASS` (the row is rejected outright, not re-interpreted) |
| 1 — print coverage < 1.0 | `CaseI91` 0/71, `S92` 11/16 | theorem-only coverage with declaration kinds resolved; `UNPRINTED=<n>` plus the **names** in the summary | `PASS` |
| 2 — `def : Prop` inside a `printed/total` figure | `S91` 6/6, `S92` 12/12 | `defs_prop_printed` is its own column, never the numerator or the denominator; an unprinted `def:Prop` forces `PASS_PARTIAL` | `PASS` bought by a `def` |
| 3 — md5 drift between summary and file | `CaseI91` 4 rewrites | `md5_before` **and** `md5_after` per run, hard `MD5_STABLE=yes\|no`, plus `--reaudit` re-hashes the file at verdict time (`DRIFT a→b`) | `PASS` on stale bytes |
| 5 — failed gate, report claiming PASS | 0 counted, 2 near-misses | `verdict()` is the only decision function and reads only the record; no report is parsed, so a lane's prose cannot enter | `PASS` over a failed gate |
| 6 — CRLF/BOM phantom targets | 0 in the eleven modules, 69 files tree-wide | `\r`→space **on read** (offsets and line numbers preserved), never a rewritten file; CRLF control + LF-equality self-test | phantom `UNPRINTED` / phantom targets |
| 7 — `-M1536` cap hits (`maxErrors` truncates the tail) | `CaseI91` 100 hits | `memcap` and `maxerrors` are their own counters and fail **even at `EXIT=0`** | `PASS` |
| 9 — wrapped axiom lists (audit's own first false defect) | `Round136` 4 rows wrapped over 3 lines | rows are joined to the closing `]` before counting, with a regression self-test | a false "summary has rows the log lacks" |
| 11 — `abbrev : Prop` treated as an obligation | `A293 n10CutVerdict` | `abbrev_prop` and `abbrev_data` are separate counters, distinct from `defs_prop`; neither is ever a theorem | an `abbrev` counted as an open `def` |
| hazard 8.2 — evidence is not append-only | `A294`'s and `Round137`'s logs were overwritten by their own retries | `<Name>.attempts.log` is opened `"a"` and receives the full log of every attempt with its own `md5_before/EXIT/verdict` header | the *erasure of a failure*, and therefore "unverified" laundering a failure |

Two additional impossibilities the commission asked for by name:

* **a missing `.lean` is `FAIL`, never a skip** — measured, not asserted: gating
  `/tmp/g28demo/nonexistent/B.lean` produced a `FAIL` row
  (`/tmp/g28demo/nonexistent/B.lean  -  -  -1  0  0/0  0  GATE_VERDICT=FAIL`) and the reason
  line `source file does not exist (a missing .lean is FAIL, never a skip)`.
* **`PASS` requires a print row for every theorem *and* every `def : Prop`** — hence
  `PASS_PARTIAL` on `A294`/`Round137` above, and hence `PASS` is unreachable for a module
  whose obligations are unprinted.

---

## 5. Controls that actually fired on real Lean, not just in fixtures

**(a) class 8, reproduced end to end** — a 6-line module in `/tmp/g28demo` whose *source*
contains no `sorry` token (`-DwarningAsError=true`, `-M1536`):

```lean
theorem demo_recovers : (1 : Nat) = 2 := by
  rw [Nat.add_comm]
#print axioms demo_recovers
```

Lean 4.36 emits `error: Tactic 'rewrite' failed: Did not find an occurrence of the pattern ?n + ?m`
**and then** `'demo_recovers' depends on axioms: [sorryAx]`. The gate on that file:

```
--- gate /tmp/g28demo/DemoSorryAx.lean
    EXIT=1 errors=1 warnings=0 memcap=0 SORRYAX_IN_LOG=1 printed=1/1 defs_prop=0/0 UNPRINTED=0 verdict=FAIL
    reason: EXIT=1 (nonzero)
    reason: 1 error: line(s)
    reason: SORRYAX_IN_LOG=1: error recovery synthesised sorryAx
```

Note `printed=1/1`: coverage was 100 % on the poisoned declaration. The `errors` and
`sorryAx` checks are independent `AND`s in `verdict()`, so a hypothetical recovery that
leaves `EXIT=0` still fails — that is self-test N-group control
`rec{SORRYAX_IN_LOG=1, exit=0, errors=0} → FAIL`.

**(b) class 4 / class 3, rejected in a real directory** — `/tmp/g28c4` containing one summary
with its `EXIT=` line deleted and one whose `md5_after` was corrupted:

```
Drifted     0 0  8  8  0  DRIFT 00000000->5a54e85c  DRIFT
Truncated   - 0  8  8  0  match                     REJECTED_NO_EXIT
REAUDIT: 2 summary file(s): rejected_no_exit=1 drift=1 no_verdict=0 not_pass=0 foreign_format=0
```

Exit code `1`. A summary that cannot be joined to a finished gate is not read as "unverified";
it is refused.

**(c) the round-26 archive, re-audited** — 13 summaries, `rejected_no_exit=0 drift=0
not_pass=0 foreign_format=13`: those gates finished (`EXIT=0`, md5 still matching) but never
wrote a `GATE_VERDICT=` line, so this tool reports `NO/FOREIGN_FORMAT` and invents nothing.

**(d) format heterogeneity is real, and it lives in this round's archive directory.** While
this lane ran, four *other* round-28 lanes (`A295CutFreenessWidthStructure`,
`CaseI92SeventeenthFamilyWitness`, `S96PrunerSurvivorCompleteness`,
`S98BotOccupiedWordCharacterization`) wrote their own `.summary` files into the same dated
directory in the round-27/round-26 key conventions (`FILE=`, `MD5_BEFORE=`, `PRINT_ROWS=`,
no `GATE_TOOL=`), and the count grows while a lane is running. Snapshot of `--reaudit` on
that directory: 9 summaries, `rejected_no_exit=0 drift=0 not_pass=2 foreign_format=4` — the
foreign ones are classified, not mis-parsed, and never converted into a verdict. This is why
the index is written twice (`INDEX.tsv` for the commission, `INDEX.LANE-F8.tsv` as the
collision guard).

**(e) write footprint, from the file's own `open()` sites.** 13 `open()` calls: 6 read-only
(`"rb"`/default on sources, logs, summaries), 5 write sites in the archive
(`<Name>.lean.log` `"wb"`, `<Name>.attempts.log` `"a"`, `<Name>.summary` `"w"`, `INDEX.tsv` +
`INDEX.LANE-F8.tsv` `"w"`), 1 write site in the selftest's `tempfile.mkdtemp()` directory,
and 2 read-only byte comparisons in the CRLF control. No `os.remove`, no `os.rename`, no
`os.replace`, no `shutil.*` anywhere except `rmtree` on that temp directory; no
`subprocess` call other than the single `lean` invocation per module. After seven full runs
(7 attempt headers in each `.attempts.log`, nothing truncated) the five sources still have
their round-27 mtimes and `md5_before == md5_after`.

---

## 6. Self-tests: `SELFTEST_PASS=28/28 (positive=15 negative=13)`, on every invocation

Printed by the tool and re-checked here; a failing control aborts with a non-zero exit before
any module is gated. Fixtures are built in a temp dir (sources, CRLF twin, synthetic logs) —
no fixture on disk in the repository, no `sorry`-tolerant fallback anywhere.

**Positive (must be detected / kept):** synthetic `[propext, sorryAx]` row parsed and named ·
`SORRYAX_IN_LOG` counts and names the poisoned declaration · a 3-line wrapped axiom list joins
to **one** row with 3 axioms · `does not depend on any axioms` is an axiom-free row ·
`error:`/`warning:`/`excessive memory consumption`/`maximum number of errors` counters ·
`def foo : Prop := True` is a **def**, and never in the theorem set · `def f : Nat → Prop` is a
def whose head is not `Prop` · `theorem`/`lemma`/`private theorem` all recognised · comments and
docstrings contribute no declarations · namespace-qualified names resolve (`Demo.NS.t_one`) ·
print directives counted, parsed and resolved · `printed = {t_one, propDef}` i.e. coverage 1/3
measured honestly · CRLF twin parses identically (same names, same targets, same line numbers) ·
a clean record is `PASS` · `render_summary` → `read_summary` round-trip preserves `EXIT=` and
`GATE_VERDICT=`.

**Negative (must be rejected / flagged):** summary without `EXIT=` rejected · non-numeric
`EXIT=` rejected · `SORRYAX_IN_LOG=1` with `EXIT=0` is `FAIL` · an unprinted theorem yields
`UNPRINTED=1` · unprinted theorem ⇒ `PASS_PARTIAL` · unprinted `def : Prop` ⇒ `PASS_PARTIAL` ·
`errors>0` with `EXIT=0` ⇒ `FAIL` · `memcap>0` with `EXIT=0` ⇒ `FAIL` · missing `.lean` ⇒
`FAIL` without raising · `MD5_STABLE=no` ⇒ `FAIL` (and the fact appears in the summary and in
`fail_reasons`) · a truncated axiom row (`[propext, sorryAx` + EOF) is flagged and ⇒ `FAIL` ·
a 0-byte log with `EXIT=0` is `UNVERIFIED`, never `PASS` · the CRLF control is not vacuous (the
raw bytes really differ and really contain `\r`).

---

## 7. What this gate does **not** establish

1. `PASS` means: *the kernel accepted this file, with this source md5, these axioms, and a
   print row for every obligation*. It says nothing about whether the statement is the lemma
   the round wanted, and nothing about `t > 14` or any open conjecture.
2. 62 of the 71 rows rest on `propext` / `Classical.choice` / `Quot.sound`. Those are Lean's
   own axioms, not a defect, but they are **not** kernel-free arithmetic, and no ratio here
   should be read as "proved without assumptions".
3. Coverage is coverage of *this file's* declarations. It cannot see a theorem that should
   exist and was never written, and a `private` helper that is never printed makes the module
   `PASS_PARTIAL` — honest, but it means `PASS` is a floor, not a ceiling, on what a lane
   ought to print.
4. Imports are whatever `LEAN_PATH` resolves at that second. A stale dependency `.olean`
   makes the module pass without re-checking the dependency; gate the dependency too.
5. It cannot detect a *false* theorem. It detects an *unproved* one, and it does that by
   refusing to look anywhere but at the log.
6. The archive directory is shared with other round-28 lanes (observed above), so
   `INDEX.tsv` can be overwritten by another tool; `INDEX.LANE-F8.tsv` is this lane's copy,
   and `--archive` can point anywhere.

---

## 8. Verdict

```
    SELFTEST_PASS=28/28 (positive=15 negative=13)
    modules gated: 5   EXIT=0: 5/5   errors: 0   warnings: 0   memcap: 0
    SORRYAX_IN_LOG=0: 5/5      md5 stable: 5/5      md5 drift since: 0
    theorem print coverage: 70/70;  def:Prop coverage: 1/4;  UNPRINTED=3
    GATE_VERDICT: PASS x3 (S95, B149, CaseI91b)  PASS_PARTIAL x2 (Round137, A294)  FAIL x0
    tool exit code 1 (two modules are PASS_PARTIAL, not PASS)
```

Class **8** and class **4** are now impossible to reach a `PASS` through, and class 1/2/3/7
each have a counter that is measured rather than claimed. The two `PASS_PARTIAL` rows are the
round's remaining honest gap, and they are named at declaration level: three open `def : Prop`
obligations (`Round137` ×2, `A294` ×1) with no axiom row.

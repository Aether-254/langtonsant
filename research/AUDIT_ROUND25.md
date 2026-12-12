# AUDIT — Round 25, lane F9: a **mechanical** `#print axioms` inflation audit

Status: **tool built, self-tested (63 assertions), run over the nine round-24 gated
modules, and the `CaseI85` claim reproduces exactly.** Files written, and only these two:

* `scripts/audit_print_coverage.py` — new, stdlib only, deterministic, 63 self-test
  assertions, reads a `.lean` file and prints; it never compiles, never writes, never
  invokes Lean.
* `research/AUDIT_ROUND25.md` — this file.

Nothing else was touched: no `.lean` file was created, edited or compiled, `lake build`
and `lean` were never run, and `research/AUDIT_ROUND24.md` and `scripts/bp143_census.py`
were read only.

---

## 1. How to run it (the Lead can re-run every number below)

```bash
cd /root/langtonsant

# 0. self-test first (prints the assertion count and exits)
python3 scripts/audit_print_coverage.py --self-test
#   -> self-tests: 63 assertions passed

# 1. one file, with the gate log joined in for the actual axiom readout
python3 scripts/audit_print_coverage.py CaseI85SixteenthFamilyExtend.lean \
    --gate-log-dir research/gate-logs-2026-12-09-round24

# 2. the whole round-24 audit set (detail per file + the summary table)
python3 scripts/audit_print_coverage.py \
    CaseI85SixteenthFamilyExtend.lean \
    scratch-codex/persist-bprime/B146PortVoltageWindowInduction.lean \
    scratch-codex/persist-c/Round134RankThreeFiniteWindowBound.lean \
    scratch-codex/persist-a-width/A291WidthEightTenUniversal.lean \
    scratch-codex/persist-bprime/B145EvenMidpointLayerBalanceReduction.lean \
    scratch-codex/persist-d/CaseI89Fam16RemainingClasses.lean \
    scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean \
    scratch-codex/persist-b/S85LayerTablePeriodGapGeneral.lean \
    scratch-codex/persist-b/S86SpanSixEnvelopeBlockCertificate.lean \
    --gate-log-dir research/gate-logs-2026-12-09-round24
```

Properties the Lead can check:

* **Deterministic.** Two consecutive runs of command (2) are byte-identical; both
  produce stdout `md5 = 38fbeb71695e91b17f5d2171d39d0937` (via `| md5sum`).
* **Self-tests run on every invocation** (not just with `--self-test`); a failure
  aborts with exit code 2 and prints the failing assertion labels. That is why the
  banner line `audit_print_coverage.py v1.0  --  self-tests: 63 assertions passed`
  appears on stderr in every run.
* **Exit codes:** `0` ok, `1` no file argument, `2` self-test failure, `3` missing input.
* `--gate-log-dir DIR` is optional. Without it the tool refuses to call anything
  "axiom-free" and says so in the line it prints
  (`genuine theorems (NO gate log supplied, so 'axiom-free' is not tested; ...)`).
  With it, the AF test is read from `DIR/<stem>.lean.log` (falling back to `<stem>.summary`),
  i.e. from the gate's own `#print axioms` output — not guessed.
* `--json` emits the same data as JSON for machine diffing (keys sorted, list order
  stable), so a future round can diff two rounds mechanically.
* `--quiet` prints only the one-row-per-file table; `--table` adds it after the detail
  (automatic when more than one file is given).

---

## 2. Definitions the tool applies (stated so no row is ambiguous)

Comment stripping, because round 24's own grep-based count was confused by comments:
source is first passed through a character-exact stripper that blanks `/- … -/`
(*nested*, which also covers `/-!` and `/--`), `--` line comments, double-quoted
string interiors and char-literal interiors, **replacing them with spaces so every
byte offset and line number still maps to the original file**. Tokenising — including
the forbidden-token scan — happens only after that.

`printed` = the declaration named by a `#print axioms` statement in the source
(comment-stripped first, so a `#print axioms` quoted inside a docstring does not count;
duplicate statements are counted once per declaration and flagged as duplicates).

`body-class` of a printed declaration, from the source body text:

| class | rule | counts as `genuine`? |
|---|---|---|
| `rfl` | body is literally `rfl` / `Eq.rfl` | **no** |
| `iff-rfl` | body is literally `Iff.rfl` | **no** |
| `self-decide` | body is `decide`/`decide +kernel` and the goal is a `∧`-chain of closed equalities with textually identical operands (`59 = 59`), after dropping type ascriptions and substituting same-file `def x : Nat := <literal>` | **no** |
| `numeral-decide` | `decide`, goal is closed numeral arithmetic with **non**-identical operands (`37 + 1 = 38`), after the same substitution | yes (dropped by `substantive`) |
| `const-decide` | `decide`, goal closed but mentions named constants (`checkBlock 18 0 256 = true`) | yes |
| `open-decide` | `decide`, goal mentions a *declaration binder* | yes (needs eyes) |
| `native-decide` | `native_decide` — a different trust base | yes (needs eyes) |
| `re-export` | body is a bare identifier, or a `⟨a, b⟩` of bare identifiers — the proof already existed elsewhere | yes (dropped by `substantive`) |
| `trivial-term` | body is a bare `trivial` / `True.intro` | yes (dropped by `substantive`) |
| `proof` | anything else | yes |
| `term` / `none` | a `def`-body term / no body | n/a (not a theorem) |

Two labelled filters, never silently interchanged:

* **`genuine`** (the Mission's definition): printed ∧ `theorem`/`lemma` ∧
  log-AF ∧ body not `rfl`/`iff-rfl`/`self-decide`.
* **`substantive`** (strictly stronger, this tool's editorial reading, reported
  alongside): also drops `numeral-decide`, `re-export`, `trivial-term`.

`headline family` = mechanical inference, no hand-written list: every
`theorem`/`lemma` name is split at its first `_`, and the stem with the most
declarations wins (ties: longer stem, then lexicographic). The inferred prefix is
always printed, and the full family table is printed with it, so a disagreeing reader
can pick another stem and read the numbers straight off the same output.

Open/accounting inventory: every `def`/`abbrev` whose declared result type is exactly
`Prop` or exactly `Nat`, listed with line, name, `printed`/`unprinted`, and body class
(`term`, not `proof` — these are terms, so "depends on no axioms" is vacuous for them).

---

## 3. The nine round-24 gated modules — machine table

Produced by command (2). `pr` = `#print axioms` statements, `ds` = distinct names,
`th` = `theorem`+`lemma`, `df` = `def`+`abbrev`, `cov` = distinct printed
`theorem`/`lemma` ÷ all `theorem`/`lemma`, `gen` = `genuine` without the AF test,
`sub` = `substantive`, `AF` = axiom-free names ÷ distinct printed names (from the gate
log), `gAF` = `genuine` ∧ AF, `fb` = forbidden-token hits in **code**.

| # | module (md5, lines) | pr | ds | th | df | headline family | fam cov | cov | gen | sub | AF | **gAF** | fb |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `CaseI85SixteenthFamilyExtend.lean`<br>`3b1589f0…`, 2498 | 12 | 12 | 74 | 3 | `case85` | **3/52 = 5.8%** | 12% | 7 | 7 | 5/12 | **0** | 0 |
| 2 | `persist-bprime/B146PortVoltageWindowInduction.lean`<br>`fa899e50…`, 285 | 11 | 11 | 17 | 2 | `b146` | 10/10 | 65% | 10 | 10 | 1/11 | **0** | 0 |
| 3 | `persist-c/Round134RankThreeFiniteWindowBound.lean`<br>`7f64d17b…`, 348 | **28** | **14** | 14 | 8 | `r134` | 13/13 | 100% | 13 | 12 | 9/14 | 8 | 0 |
| 4 | `persist-a-width/A291WidthEightTenUniversal.lean`<br>`8ff55936…`, 273 | 21 | 21 | 20 | 4 | `n10` | 7/7 | 95% | 19 | 17 | 12/21 | 10 | 0 |
| 5 | `persist-bprime/B145EvenMidpointLayerBalanceReduction.lean`<br>`9c0d1c10…`, 200 | 7 | 7 | 7 | 1 | `b145` | 7/7 | 100% | 7 | 7 | 2/7 | 2 | 0 |
| 6 | `persist-d/CaseI89Fam16RemainingClasses.lean`<br>`2c034000…`, 634 | 35 | 35 | 33 | 3 | `witness` | 7/7 | 100% | 22 | 21 | 18/35 | 5 | 0 |
| 7 | `persist-d/CaseI86SeventeenthFamilyPrefix.lean`<br>`59fb4027…`, 862 | 10 | 10 | 35 | 33 | `case86` | **3/12 = 25%** | 29% | 8 | 8 | 3/10 | 1 | 0 |
| 8 | `persist-b/S85LayerTablePeriodGapGeneral.lean`<br>`f647e8b3…`, 280 | 12 | 12 | 11 | 4 | `s85` | 11/11 | 100% | 11 | 11 | 4/12 | 3 | 0 |
| 9 | `persist-b/S86SpanSixEnvelopeBlockCertificate.lean`<br>`2dd10b3d…`, 271 | 21 | 21 | 18 | 3 | `s86` | 18/18 | 100% | 18 | 18 | 1/21 | **0** | 0 |
| | **total** | **157** | **143** | **229** | **61** | | | **58%** | 115 | 111 | **55/143** | **29** | **0** |

What the 55 axiom-free names actually are (joined against declaration kind and body
class, from the same run — this is the whole point of the tool):

| file | AF names | `def` (not a theorem) | `rfl` | `Iff.rfl` | `self-decide` | genuine AF |
|---|---|---|---|---|---|---|
| `CaseI85` | 5 | **3** (`def … : Prop`) | 2 | 0 | 0 | **0** |
| `B146` | 1 | 0 | 0 | **1** | 0 | **0** |
| `Round134` | 9 | 0 | 1 | 0 | 0 | 8 (1 of them a `⟨…⟩` re-export) |
| `A291` | 12 | **2** (`def … : Prop`) | 0 | 0 | 0 | 10 (7 `const-decide` leaves) |
| `B145` | 2 | 0 | 0 | 0 | 0 | 2 (1 `const-decide`, 1 `proof`) |
| `CaseI89` | 18 | **2** (`def … : Nat`) | **10** | 0 | 1 | 5 |
| `CaseI86` | 3 | 0 | 2 | 0 | 0 | 1 |
| `S85` | 4 | **1** (`def … : Prop`) | 0 | 0 | 0 | 3 (all `const-decide`) |
| `S86` | 1 | **1** (`def … : Prop`, the OPEN statement) | 0 | 0 | 0 | **0** |
| **total** | **55** | **9** | **15** | **1** | **1** | **29** |

So across the round-24 audit set: **26 of 55 "does not depend on any axioms" lines
(47%) are a `def`, a `rfl`, an `Iff.rfl` or a `decide` on identical numerals.** Only
29 are proved statements of any kind, and only 26 of those survive the stricter
`substantive` filter. `EXIT=0` buys the kernel check of everything; it buys this
number for nothing.

Print-coverage of the *unprinted* majority: 132 of 229 `theorem`/`lemma` declarations
are ever passed to `#print axioms` (58%). The two gaps are structural, not marginal:

* `CaseI85` — 52 `case85_*` closures, **3** printed (`E_b1_r6`, `W_b0_r1`, `S_b0_r6`),
  all three carrying `[propext, Classical.choice, Quot.sound]`: **0 of 52** closures
  is axiom-audited, and the 3 that are audited are axiom-ful.
* `CaseI86` — 12 `case86_*` closures, **3** printed (`E_b1_r1`, `N_b1_r2`, `S_b1_r4`),
  all three axiom-ful: again **0 of 12**.
* Everywhere else in the nine, 100% of the headline family is printed, so the gap is
  concentrated in exactly the two files that are replays of the same generator.

---

## 4. Verbatim output — four of the nine files

Reproduced by the commands in §1, unedited. (Chosen to show, in order: the reproduction
case, its replay, the double-count, and the "the open marker is the only AF name" case.)

### 4.1 `CaseI85SixteenthFamilyExtend.lean`

```
=== FILE  CaseI85SixteenthFamilyExtend.lean
    md5=3b1589f0fc77802b110fa7d18eaee3e8  lines=2498  bytes=144247  crlf=0
    declarations: def=3  theorem=74
    theorem/lemma total: 74 ; printed theorem/lemma targets: 9
    forbidden-token scan (comment+string stripped): 0 hit(s) 
    #print axioms: 12 statement(s), 12 distinct name(s)
    print targets -> source declaration kind / body class:
        line 2484  X85_r0hi                                       theorem    bare-name    body=proof          axioms
        line 2485  X85_r1lo                                       theorem    bare-name    body=proof          axioms
        line 2486  X85_r6                                         theorem    bare-name    body=proof          axioms
        line 2487  c85_r6                                         theorem    bare-name    body=proof          axioms
        line 2489  LangtonsAnt.CaseI85.case85_E_b1_r6             theorem    exact        body=proof          axioms
        line 2490  LangtonsAnt.CaseI85.case85_W_b0_r1             theorem    exact        body=proof          axioms
        line 2491  LangtonsAnt.CaseI85.case85_S_b0_r6             theorem    exact        body=proof          axioms
        line 2492  LangtonsAnt.CaseI85.caseI85_step_open          def        exact        body=term           AF
        line 2493  LangtonsAnt.CaseI85.caseI85_no_drift_open      def        exact        body=term           AF
        line 2494  LangtonsAnt.CaseI85.caseI85_q6_full_linear_excess_open def        exact        body=term           AF
        line 2495  LangtonsAnt.CaseI85.a84_ext_spec               theorem    exact        body=rfl            AF
        line 2496  LangtonsAnt.CaseI85.b84_ext_spec               theorem    exact        body=rfl            AF
    headline family prefix: 'case85'  (52 theorem/lemma declarations)
        print coverage: 3/52 = 5.8%
        all theorems printed: 9/74 = 12.2%
        other families (decls, printed): X85=3/10, c85=1/10, a84=1/1, b84=1/1
    genuine AXIOM-FREE theorems: 0  (of 9 printed theorem targets; = theorem/lemma AND log-AF AND body not rfl/Iff.rfl/decide-identical)
        ignoring the axiom-free test (kind + body class only): 7 of 9
        stricter 'substantive' (also drops numeral-decide, re-exports, trivial-terms): 7 of 9 printed [AF: 0]
        body-class histogram over printed theorems: {"proof": 7, "rfl": 2}
    open/accounting, NOT results: 3 `def ... : Prop`, 0 `def ... : Nat`
        line 2449  caseI85_step_open                  : Prop  printed    def      body=term
        line 2460  caseI85_no_drift_open              : Prop  printed    def      body=term
        line 2471  caseI85_q6_full_linear_excess_open : Prop  printed    def      body=term
    printed NON-theorems (a `#print axioms` line on these is not progress):
        line 2449  caseI85_step_open                  def      : Prop       AF
        line 2460  caseI85_no_drift_open              def      : Prop       AF
        line 2471  caseI85_q6_full_linear_excess_open def      : Prop       AF
    gate log research/gate-logs-2026-12-09-round24/CaseI85SixteenthFamilyExtend.lean.log: 12 line(s), 12 distinct name(s), 5 axiom-free
```

### 4.2 `persist-d/CaseI86SeventeenthFamilyPrefix.lean`

```
=== FILE  scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean
    md5=59fb402736f021d9a3833da35d51d264  lines=862  bytes=48508  crlf=0
    declarations: def=33  theorem=35
    theorem/lemma total: 35 ; printed theorem/lemma targets: 10
    forbidden-token scan (comment+string stripped): 0 hit(s) 
    #print axioms: 10 statement(s), 10 distinct name(s)
    print targets -> source declaration kind / body class:
        line 850   phi86_reduce                                   theorem    bare-name    body=proof          axioms
        line 851   k86_r0                                         theorem    bare-name    body=proof          axioms
        line 852   X86_r1                                         theorem    bare-name    body=proof          axioms
        line 853   c86_r2                                         theorem    bare-name    body=proof          axioms
        line 854   case86_E_b1_r1                                 theorem    bare-name    body=proof          axioms
        line 855   case86_N_b1_r2                                 theorem    bare-name    body=proof          axioms
        line 856   case86_S_b1_r4                                 theorem    bare-name    body=proof          axioms
        line 857   pred86_clause_count                            theorem    bare-name    body=const-decide   AF
        line 858   a86_spec                                       theorem    bare-name    body=rfl            AF
        line 859   b86_spec                                       theorem    bare-name    body=rfl            AF
    headline family prefix: 'case86'  (12 theorem/lemma declarations)
        print coverage: 3/12 = 25.0%
        all theorems printed: 10/35 = 28.6%
        other families (decls, printed): X86=1/6, c86=1/6, k86=1/4, m86=0/3, pred86=1/1, phi86=1/1, a86=1/1, b86=1/1
    genuine AXIOM-FREE theorems: 1  (of 10 printed theorem targets; = theorem/lemma AND log-AF AND body not rfl/Iff.rfl/decide-identical)
        ignoring the axiom-free test (kind + body class only): 8 of 10
        stricter 'substantive' (also drops numeral-decide, re-exports, trivial-terms): 8 of 10 printed [AF: 1]
        body-class histogram over printed theorems: {"const-decide": 1, "proof": 7, "rfl": 2}
    open/accounting, NOT results: 3 `def ... : Prop`, 4 `def ... : Nat`
        line 815   caseI86_step_open                  : Prop  unprinted  def      body=term
        line 826   caseI86_no_drift_open              : Prop  unprinted  def      body=term
        line 837   caseI86_q7_full_linear_excess_open : Prop  unprinted  def      body=term
        line 279   eastClauseCount86                  : Nat   unprinted  def      body=term
        line 280   northClauseCount86                 : Nat   unprinted  def      body=term
        line 281   westClauseCount86                  : Nat   unprinted  def      body=term
        line 282   southClauseCount86                 : Nat   unprinted  def      body=term
    gate log research/gate-logs-2026-12-09-round24/CaseI86SeventeenthFamilyPrefix.lean.log: 10 line(s), 10 distinct name(s), 3 axiom-free
```

### 4.3 `persist-c/Round134RankThreeFiniteWindowBound.lean`

```
=== FILE  scratch-codex/persist-c/Round134RankThreeFiniteWindowBound.lean
    md5=7f64d17b5a89104720bea89592f53867  lines=348  bytes=16409  crlf=0
    declarations: abbrev=4  def=4  theorem=14
    theorem/lemma total: 14 ; printed theorem/lemma targets: 14
    forbidden-token scan (comment+string stripped): 0 hit(s) 
    #print axioms: 28 statement(s), 14 distinct name(s)
        DUPLICATE print targets (14 names printed more than once -- a naive `grep -c` double-counts them):
            LangtonsAnt.Round134.r134_boundary_flip
            LangtonsAnt.Round134.r134_finwindow_antimono
            LangtonsAnt.Round134.r134_finwindow_iff_rankcap
            LangtonsAnt.Round134.r134_master
            LangtonsAnt.Round134.r134_rank_one_cap_three_finite_window
            LangtonsAnt.Round134.r134_rank_one_inhabitant
            LangtonsAnt.Round134.r134_rank_two_cap_three_finite_window
            LangtonsAnt.Round134.r134_rank_two_inhabitant
            LangtonsAnt.Round134.r134_rank_window_table
            LangtonsAnt.Round134.r134_tbBoard_peak_le_three
            LangtonsAnt.Round134.r134_tbBoard_rank12_cap_three
            LangtonsAnt.Round134.r134_window_monotone
            LangtonsAnt.Round134.r134_witness_tight
            LangtonsAnt.Round134.undMult_round126_eq
    print targets -> source declaration kind / body class:
        line 102   LangtonsAnt.Round134.undMult_round126_eq       theorem    exact        body=rfl            AF
        line 164   LangtonsAnt.Round134.r134_finwindow_iff_rankcap theorem    exact        body=proof          AF
        line 165   LangtonsAnt.Round134.r134_rank_one_cap_three_finite_window theorem    exact        body=proof          axioms
        line 166   LangtonsAnt.Round134.r134_rank_two_cap_three_finite_window theorem    exact        body=proof          axioms
        line 167   LangtonsAnt.Round134.r134_finwindow_antimono   theorem    exact        body=proof          AF
        line 204   LangtonsAnt.Round134.r134_rank_window_table    theorem    exact        body=const-decide   AF
        line 205   LangtonsAnt.Round134.r134_tbBoard_peak_le_three theorem    exact        body=proof          axioms
        line 206   LangtonsAnt.Round134.r134_tbBoard_rank12_cap_three theorem    exact        body=proof          axioms
        line 233   LangtonsAnt.Round134.r134_window_monotone      theorem    exact        body=proof          AF
        line 234   LangtonsAnt.Round134.r134_boundary_flip        theorem    exact        body=const-decide   AF
        line 259   LangtonsAnt.Round134.r134_witness_tight        theorem    exact        body=re-export      AF
        line 260   LangtonsAnt.Round134.r134_rank_one_inhabitant  theorem    exact        body=const-decide   AF
        line 261   LangtonsAnt.Round134.r134_rank_two_inhabitant  theorem    exact        body=const-decide   AF
        line 329   LangtonsAnt.Round134.r134_master               theorem    exact        body=proof          axioms
        line 335   LangtonsAnt.Round134.undMult_round126_eq       theorem    exact        body=rfl            AF  (duplicate print)
        line 336   LangtonsAnt.Round134.r134_finwindow_iff_rankcap theorem    exact        body=proof          AF  (duplicate print)
        line 337   LangtonsAnt.Round134.r134_rank_one_cap_three_finite_window theorem    exact        body=proof          axioms  (duplicate print)
        line 338   LangtonsAnt.Round134.r134_rank_two_cap_three_finite_window theorem    exact        body=proof          axioms  (duplicate print)
        line 339   LangtonsAnt.Round134.r134_finwindow_antimono   theorem    exact        body=proof          AF  (duplicate print)
        line 340   LangtonsAnt.Round134.r134_rank_window_table    theorem    exact        body=const-decide   AF  (duplicate print)
        line 341   LangtonsAnt.Round134.r134_tbBoard_peak_le_three theorem    exact        body=proof          axioms  (duplicate print)
        line 342   LangtonsAnt.Round134.r134_tbBoard_rank12_cap_three theorem    exact        body=proof          axioms  (duplicate print)
        line 343   LangtonsAnt.Round134.r134_window_monotone      theorem    exact        body=proof          AF  (duplicate print)
        line 344   LangtonsAnt.Round134.r134_boundary_flip        theorem    exact        body=const-decide   AF  (duplicate print)
        line 345   LangtonsAnt.Round134.r134_witness_tight        theorem    exact        body=re-export      AF  (duplicate print)
        line 346   LangtonsAnt.Round134.r134_rank_one_inhabitant  theorem    exact        body=const-decide   AF  (duplicate print)
        line 347   LangtonsAnt.Round134.r134_rank_two_inhabitant  theorem    exact        body=const-decide   AF  (duplicate print)
        line 348   LangtonsAnt.Round134.r134_master               theorem    exact        body=proof          axioms  (duplicate print)
    headline family prefix: 'r134'  (13 theorem/lemma declarations)
        print coverage: 13/13 = 100.0%
        all theorems printed: 14/14 = 100.0%
        other families (decls, printed): undMult=1/1
    genuine AXIOM-FREE theorems: 8  (of 14 printed theorem targets; = theorem/lemma AND log-AF AND body not rfl/Iff.rfl/decide-identical)
        ignoring the axiom-free test (kind + body class only): 13 of 14
        stricter 'substantive' (also drops numeral-decide, re-exports, trivial-terms): 12 of 14 printed [AF: 7]
        body-class histogram over printed theorems: {"const-decide": 4, "proof": 8, "re-export": 1, "rfl": 1}
    open/accounting, NOT results: 4 `def ... : Prop`, 2 `def ... : Nat`
        line 116   r134_FinWindowRankCapThree         : Prop  unprinted  def      body=term
        line 271   r134_rank_one_open                 : Prop  unprinted  def      body=term
        line 278   r134_rank_two_open                 : Prop  unprinted  def      body=term
        line 286   r134_rank_three_open               : Prop  unprinted  def      body=term
        line 83    undMult                            : Nat   unprinted  abbrev   body=term
        line 93    maxUndMult                         : Nat   unprinted  abbrev   body=term
    gate log research/gate-logs-2026-12-09-round24/Round134RankThreeFiniteWindowBound.lean.log: 28 line(s), 14 distinct name(s), 9 axiom-free
        DUPLICATE log names (14 distinct names appear more than once, so `axiomfree=<n>` counts them 2 times):
            LangtonsAnt.Round134.r134_boundary_flip
            LangtonsAnt.Round134.r134_finwindow_antimono
            LangtonsAnt.Round134.r134_finwindow_iff_rankcap
            LangtonsAnt.Round134.r134_master
            LangtonsAnt.Round134.r134_rank_one_cap_three_finite_window
            LangtonsAnt.Round134.r134_rank_one_inhabitant
            LangtonsAnt.Round134.r134_rank_two_cap_three_finite_window
            LangtonsAnt.Round134.r134_rank_two_inhabitant
            LangtonsAnt.Round134.r134_rank_window_table
            LangtonsAnt.Round134.r134_tbBoard_peak_le_three
            LangtonsAnt.Round134.r134_tbBoard_rank12_cap_three
            LangtonsAnt.Round134.r134_window_monotone
            LangtonsAnt.Round134.r134_witness_tight
            LangtonsAnt.Round134.undMult_round126_eq
```

### 4.4 `persist-b/S86SpanSixEnvelopeBlockCertificate.lean`

```
=== FILE  scratch-codex/persist-b/S86SpanSixEnvelopeBlockCertificate.lean
    md5=2dd10b3dfaded225bebdc9f6486cd0bc  lines=271  bytes=12490  crlf=0
    declarations: def=3  theorem=18
    theorem/lemma total: 18 ; printed theorem/lemma targets: 18
    forbidden-token scan (comment+string stripped): 0 hit(s) 
    #print axioms: 21 statement(s), 21 distinct name(s)
    print targets -> source declaration kind / body class:
        line 251   LangtonsAnt.S86.checkBlock                     def        exact        body=term           axioms
        line 252   LangtonsAnt.S86.s86_block_sound                theorem    exact        body=proof          axioms
        line 253   LangtonsAnt.S86.s86_block_first                theorem    exact        body=const-decide   axioms
        line 254   LangtonsAnt.S86.s86_block_last                 theorem    exact        body=const-decide   axioms
        line 255   LangtonsAnt.S86.s86_block_k40                  theorem    exact        body=const-decide   axioms
        line 256   LangtonsAnt.S86.s86_block_k45                  theorem    exact        body=const-decide   axioms
        line 257   LangtonsAnt.S86.s86_block_k150                 theorem    exact        body=const-decide   axioms
        line 258   LangtonsAnt.S86.s86_block_k176                 theorem    exact        body=const-decide   axioms
        line 259   LangtonsAnt.S86.s86_block_k417                 theorem    exact        body=const-decide   axioms
        line 260   LangtonsAnt.S86.s86_block_k436                 theorem    exact        body=const-decide   axioms
        line 261   LangtonsAnt.S86.s86_block_k537                 theorem    exact        body=const-decide   axioms
        line 262   LangtonsAnt.S86.s86_block_k539                 theorem    exact        body=const-decide   axioms
        line 263   LangtonsAnt.S86.s86_block_k609                 theorem    exact        body=const-decide   axioms
        line 264   LangtonsAnt.S86.s86_block_k645                 theorem    exact        body=const-decide   axioms
        line 265   LangtonsAnt.S86.s86_block_k720                 theorem    exact        body=const-decide   axioms
        line 266   LangtonsAnt.S86.s86_block_k777                 theorem    exact        body=const-decide   axioms
        line 267   LangtonsAnt.S86.s86_block_k779                 theorem    exact        body=const-decide   axioms
        line 268   LangtonsAnt.S86.s86_block_k816                 theorem    exact        body=const-decide   axioms
        line 269   LangtonsAnt.S86.s86_witness_block_populated    theorem    exact        body=proof          axioms
        line 270   LangtonsAnt.S86.s86_p18_full_block_certificate def        exact        body=term           axioms
        line 271   LangtonsAnt.S86.s86_envelope_open              def        exact        body=term           AF
    headline family prefix: 's86'  (18 theorem/lemma declarations)
        print coverage: 18/18 = 100.0%
        all theorems printed: 18/18 = 100.0%
    genuine AXIOM-FREE theorems: 0  (of 18 printed theorem targets; = theorem/lemma AND log-AF AND body not rfl/Iff.rfl/decide-identical)
        ignoring the axiom-free test (kind + body class only): 18 of 18
        stricter 'substantive' (also drops numeral-decide, re-exports, trivial-terms): 18 of 18 printed [AF: 0]
        body-class histogram over printed theorems: {"const-decide": 16, "proof": 2}
    open/accounting, NOT results: 2 `def ... : Prop`, 0 `def ... : Nat`
        line 225   s86_p18_full_block_certificate     : Prop  printed    def      body=term
        line 239   s86_envelope_open                  : Prop  printed    def      body=term
    printed NON-theorems (a `#print axioms` line on these is not progress):
        line 90    checkBlock                         def      : Bool       axioms
        line 225   s86_p18_full_block_certificate     def      : Prop       axioms
        line 239   s86_envelope_open                  def      : Prop       AF
    gate log research/gate-logs-2026-12-09-round24/S86SpanSixEnvelopeBlockCertificate.lean.log: 21 line(s), 21 distinct name(s), 1 axiom-free
```

---

## 5. `CaseI85` — does "genuine axiom-free theorem content = 0" reproduce mechanically?

**Yes, exactly, on all five components of the round-24 claim, with no adjustment.**

| round-24 claim | mechanical result | verdict |
|---|---|---|
| 52 `theorem case85_*` closures | headline family `case85` = 52 `theorem`/`lemma` declarations (§4.1) | reproduces (`grep -c '^theorem case85_'` = 52 independently) |
| only 3 closures `#print axioms`-audited | `print coverage: 3/52 = 5.8%` | reproduces |
| 5 "axiom-free" = 3 unproved `def : Prop` + 2 `rfl` | AF rows: `caseI85_step_open`, `caseI85_no_drift_open`, `caseI85_q6_full_linear_excess_open` all `def`, all `body=term`; `a84_ext_spec`, `b84_ext_spec` both `body=rfl` | reproduces |
| "genuine axiom-free theorem content = 0" | `genuine AXIOM-FREE theorems: 0 (of 9 printed theorem targets)` | **reproduces** |
| 74 thm + 3 def, 2498 lines, md5 `3b1589f0…` | `theorem=74  def=3`, `lines=2498`, `md5=3b1589f0fc77802b110fa7d18eaee3e8` | reproduces |

The mechanism is visible in one line of §4.1: 3 of the file's 12 printed names (25%)
are the three `_open` markers, and they are the file's three headline OPEN targets
(`CaseI85SixteenthFamilyExtend.lean:2449, 2460, 2471`). A reader of the gate summary
sees five *"does not depend on any axioms"* lines for a module whose substantive
axiom-free yield is zero.

**No disagreement with the Lead's round-24 numbers anywhere.** On the only file the two
audits share, every figure matches (see §7).

---

## 6. Top three inflation findings

**(1) `B146` — the round's single "axiom-free" result is an `Iff.rfl` unfolding of an
open `Prop`, and the open `Prop` itself is never printed.**
`B146PortVoltageWindowInduction.lean:252` is `def b146_full_lower_bound_open : Prop := ∀ …`,
the file's own headline OPEN statement (its docstring: *"This is declared as a `Prop`,
**not proved**"*). `:261` is
`theorem b146_full_lower_bound_open_unfold : b146_full_lower_bound_open ↔ (∀ …) := Iff.rfl`,
whose docstring says it exists *"so the report can quote it exactly"*. The audit block
(`:275-285`) prints the `unfold` restatement and **not** the `def`. Result: the gate log
shows `1 axiom-free` for an 11-line audit of 10 substantive theorems + 1 definitional
restatement, and `genuine AXIOM-FREE theorems: 0 (of 11 printed theorem targets)`.
This is round 24's `B146` defect confirmed mechanically, and it is the purest form:
a `↔` of a proposition with itself, dressed as an unfolding.

**(2) `S86` — the only axiom-free name in the file is the OPEN statement, and both
`def : Prop` open targets sit inside the audit block.**
Of 21 printed names, exactly one is AF: `s86_envelope_open` (`:239`), a `def … : Prop`
that the file describes as *"still unproved"*. Its sibling
`s86_p18_full_block_certificate` (`:225`, also `def … : Prop`, also open) is printed too.
Meanwhile all 16 `decide +kernel` block certificates (`s86_block_first/last` +
`s86_block_k40 … k816`, at `:138-199`) carry `[propext]`, so `axiomfree=1` here means
*the open goal counts and none of the 16 certificates do* — the exact inversion of what
a reader will take from the number. `genuine AXIOM-FREE theorems: 0 (of 18)`. Same
shape, milder dose, in `A291` (2 of 12 AF names are `def … : Prop` open markers) and
`S85` (1 of 4).

**(3) `Round134` — the round-23 `Round133` double-count is already back in the round-24
module.** `#print axioms: 28 statement(s), 14 distinct name(s)`, and the gate log's 28
lines are those 14 names twice. Any `axiomfree=<n>` counter built by counting log lines
reports **18** for a true **9**. Round 24 recorded this exact defect against
`Round133RankThreeFiniteWindowCertification`; `Round134RankThreeFiniteWindowBound` is
the next round's file from the same generator and reproduces it. (To be fair to round 24:
its nine summaries carry no `axiomfree=` counter at all, so nothing was double-counted in
round-24 prose — but the first summary that adds the counter inherits the bug. Related:
`scripts/gate_one.sh` appends `tail -25` of the Lean log; `Round134` already emits 28
lines, so a regenerated summary would silently lose 3 of them (the first occurrences of
`undMult_round126_eq`, `r134_finwindow_iff_rankcap`,
`r134_rank_one_cap_three_finite_window` — which would *hide* part of the double count
while also losing coverage information). The tool flags this as
`gate_log_shorter_than_source`; none of the nine stored round-24 logs is currently
truncated — every one has `log lines == source print statements`.)

**Runner-up, same family (worth recording):** `CaseI89`'s accounting block
(`:485-491`) is the `caseI88` circular certificate again —
`def caseI89_closed_total : Nat := 64`, `def caseI89_added_here : Nat := 5`,
`theorem caseI89_closed_total_ok : caseI89_closed_total = 59 + 5 := by decide`,
`theorem caseI89_added_here_ok : caseI89_added_here = 5 := by decide`,
`theorem caseI89_coverage : caseI88_closed_count + caseI89_added_here = 64 := by decide`.
The tool now reaches round-24's verdict *mechanically*, because it substitutes same-file
numeral-valued `def`s into a `decide` goal before classifying it: those two land in
`self-decide` / `numeral-decide`, i.e. 2 of `CaseI89`'s 18 AF names are bookkeeping —
and both accounting `def`s are themselves printed as "does not depend on any axioms".

**Reconciliation of the gate's own counters.** The nine summaries say
`forbidden_source=2/3/…` (1–3 each). Every one of those hits is inside a docstring
("Trust base: pure kernel only. No ``sorry``, no ``axiom``…", `CaseI85:44-45`,
`B146:19,49-50`, `A291:29-30`, `S86:21`). With comments stripped, the code token scan
finds **0** — no `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`,
`implemented_by`, `unsafe` or `Lean.ofReduceBool` in any of the nine. That counter is a
raw-line `grep` and its only observed value is a false positive.

---

## 7. Disagreement check against the Lead's round-24 numbers

None found. On `CaseI85`, the one module both audits cover, the tool reproduces every
figure in §5 (md5, 2498 lines, 74 thm / 3 def, 12 prints, 5 AF = 3 `def : Prop` + 2
`rfl`, 52 closures with 3 audited, "substantive axiomatic yield 0"). Two places where
this audit *extends* rather than contradicts round 24, both flagged above:

1. round 24 filed the duplicate-print defect under *round 23* (`Round133`, 44 lines for
   22 names). It is present in round 24's own `Round134` (28 lines for 14 names), and
   the tool now reports it directly rather than by hand.
2. round 24 called `CaseI88`'s `caseI88_closed_count_ok` "circular" by reading the
   source (`59 = 59`). The tool derives that classification mechanically for the
   `CaseI89` analogue via same-file `def` substitution (`§6`, runner-up), and it will
   do the same for the `CaseI83` `def … : Nat := 54` instance if pointed at that file.

One place where I decline to agree *in wording*: round 24's table labels `CaseI85`'s
`AF-thm = 2`. That is true as "printed theorem/lemma names that are AF", but both are
`rfl` restatements, so it invites "2 theorems" where the honest count is **0**. The tool
therefore reports `genuine AF` next to raw `AF` in every row, which is what §3's second
table is for.

---

## 8. What this tool cannot see

1. **It cannot evaluate or see the elaborated goal.** It never runs Lean. `decide`
   classification is from the *stated* goal text; `self-decide` is a syntactic identity
   test after dropping type ascriptions and substituting same-file numeral-valued
   `def`s. A tautology routed through an *imported* definition stays `const-decide`
   (this is exactly why `caseI89_coverage` — which mentions `caseI88_closed_count`, a
   `def` living in `CaseI88` — is `const-decide` and not `numeral-decide`), and
   `caseI89_closed_total_ok` (`64 = 59 + 5`) is only caught as
   non-identical-numeral arithmetic, not as "obviously trivial".
2. **It cannot judge mathematical content.** Nothing here detects vacuity, an
   uninhabited hypothesis bundle, or an uninstantiated `∀ t` closure. `genuine` means
   "a proved statement with a non-degenerate proof shape", nothing more.
3. **`decide` is not read through tactics.** `by unfold a b c; decide` is classified as
   a `decide` leaf (only `unfold` and named definitions may precede it), but
   `by refine ⟨…, by decide, by decide⟩` is `proof`. So
   `s86_witness_block_populated` and `r134_tbBoard_peak_le_three` (a `rcases` wall whose
   every branch ends in `decide`) are classified by surface shape and land in `proof`,
   which flatters them: they are mostly decision procedure.
4. **`private` declarations cannot be resolved** (Lean mangles the printed name). The
   tool reports `private-mangled` / `UNRESOLVED` and *excludes* them from the coverage
   numerator rather than guessing; `ambiguous` is reported when a short name matches
   more than once. In these nine files every print target resolved (`exact` or
   `bare-name`), so no row is affected.
5. **Declaration detection is line-based**: keyword at a line start with an optional
   attribute/modifier prefix. A local `def` indented inside a `where` block would be
   counted as a top-level declaration. None occurs in the nine files audited here.
6. **Bodies are classified, not inspected.** Equation-style (`def f : Nat | 0 => 0`)
   and `where` bodies get class `proof`; term-level `show`/`have` chains are `proof`.
7. **The gate-log join trusts the log.** If a log was truncated by `tail -N`, AF status
   is simply missing for the dropped names; the tool warns when the log has fewer lines
   than the source has `#print axioms` statements, but it cannot detect a lossless
   truncation (e.g. one that drops only comments).
8. **It never reads `.olean`, `lakefile.toml` or the gate scripts**, so it cannot tell
   whether a module was actually built with the flags it claims, or whether the module
   set it was pointed at is the module set that was gated.
9. **`lines` is `wc -l` (newline count)**, deliberately, so it matches the round-24
   summaries byte-for-byte; `bytes` and `crlf` counts are reported alongside so a
   different checkout shows up immediately.

---

## 9. Provenance

* Tool: `scripts/audit_print_coverage.py`, 1 file, stdlib only (`argparse`, `bisect`,
  `hashlib`, `json`, `os`, `re`, `sys`), no network, no subprocesses, no Lean.
* Self-tests: **63 assertions**, 6 embedded synthetic Lean sources (comment stripping,
  string interiors, namespace/section frames, family inference, all nine body classes,
  all nine forbidden tokens, gate-log parsing/join/duplicate/truncation flags, CRLF).
* Inputs: the nine modules listed in §3 at the md5s in §3, plus the nine
  `research/gate-logs-2026-12-09-round24/*.lean.log` files. Inputs were opened
  read-only; the only file this lane wrote besides the tool is this report.
* No `lake build`, no `lean`, no `.olean` was produced or consumed.

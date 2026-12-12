# AUDIT — Round 26, lane F9: print coverage / `def`-as-result / forbidden tokens / md5 drift

Status: **tool built, self-tested (43 assertions), run over the seven round-25 modules, and every
claim it makes is cross-checked against an independent oracle** (the gate's own `#print axioms`
output, which agrees with the parser on all 14 log files).

Files written, and **only** these two:

* `scripts/audit_round26.py` — stdlib only, deterministic, 43 self-test assertions that run on
  *every* invocation and abort with exit code 2 if one fails. It never compiles, never runs Lean,
  never writes.
* `research/AUDIT_ROUND26.md` — this file.

Nothing else was touched. No `.lean` file was created, edited or compiled; `lake build` and `lean`
were never run; `research/CAMPAIGN_STATE.md` was read only; the gate logs were read only.

---

## 1. How to run it (every number below is reproducible)

```bash
cd /root/langtonsant

python3 scripts/audit_round26.py --self-test     # self-tests: 43 assertions, all passed
python3 scripts/audit_round26.py                 # the seven modules, full detail + table
python3 scripts/audit_round26.py --quiet         # table only
python3 scripts/audit_round26.py --json          # machine readable (keys sorted)
python3 scripts/audit_round26.py --crlf-census   # CRLF census of the tree
python3 scripts/audit_round26.py --crlf-control  # live CRLF parse control
```

Determinism: two consecutive `--json` runs are byte-identical (`md5=0205e91282eb47677090c4f8b28d96e6`), two text runs are
byte-identical (`md5=ef944c410a6d51cd16eb7d75440b6010`). Exit codes: `0` ok, `1` no argument, `2` self-test failure,
`3` missing input.

The hashes are stable **given** the gate-log directories, and the two quoted above were taken
from the finished round-26 state (01:57 local onwards; re-verified after the gate completed:
`0205e912…` / `ef944c41…`, identical). A run taken at 01:50 — while the round-26 gate was still
writing — legitimately reported fewer md5 records and one `<EMPTY GATE LOG>` flag for `B147`
(§7.3). That is a snapshot difference, not nondeterminism: same inputs, same bytes.

---

## 2. What the tool measures, and the parsing decisions that make the numbers trustworthy

### 2.1 Comment/string stripping is a prerequisite, not a nicety

`strip_source()` walks the text **once** and blanks (a) `/- … -/` including *nested* blocks (which
covers `/-!` and `/--`), (b) `--` line comments, (c) double-quoted string interiors with backslash
escapes, (d) character literals `'a'`. It records a per-character *mode map*, so one pass yields
both the code text and the prose text at identical offsets. Every count in this report
(declarations, `#print axioms`, forbidden tokens) is taken from the code text.

Why it matters here, measured:

| file | `#print axioms` raw grep | after stripping | what the difference is |
|---|---|---|---|
| `S87…` | 57 | **56** | line 104: `` `#print axioms` for every public theorem is … `` |
| `S88…` | 4 | **3** | docstring: `` `#print axioms` for every public theorem is at the bottom `` |
| `B147…` | 32 | **31** | line 63 prose mentions `#print axioms`; line 64 is prose starting with the word `theorem` |
| `Round135…` | 29 | **28** (14 distinct) | a docstring wraps `` `#print `` / `axioms` across a newline |
| `S89…`, `A292…`, `CaseI90…` | 7 / 17 / 10 | 7 / 17 / 10 | no prose mentions |

The same stripping makes the declaration count honest: `B147`'s raw `grep -c '^\s*theorem'`
returns **32**, one of which is the prose line `  theorem is printed at the bottom.` — the real
count is **31**.

### 2.2 CRLF: the F15 bug class, avoided by construction and then measured

Audit F15 (`CAMPAIGN_STATE.md` §FP.5) produced **69 phantom dangling `#print axioms` targets** from
two parser bugs. Both are structurally impossible here:

1. **`[ \t]*$` under CRLF.** Nothing anchors on whitespace-before-newline, and the text is never
   mutated in place: the raw bytes are read, then `\r` is replaced by a **space**
   (`text.replace("\r", " ")`) — offset-preserving *and* line-count-preserving, so every reported
   line number maps back to the original file while no regex can ever see a stray `\r`. The CR
   count is reported per file (`crlf=`, `lone_cr=`).
2. **`end NAME` unwinding.** Frames are `(label, is_namespace)`. `end NAME` pops frames until it
   pops one whose last dotted component equals `NAME`; a `section NAME` frame carries a name but
   contributes **nothing** to the namespace prefix (Lean section names are not part of a
   declaration name); and an `end` that matches no open frame is **recorded in `ns_errors` and
   printed**, never silently swallowed. The `endname` self-test asserts all three.

Live control (§6.3): 37 CRLF frontier sources parsed raw and LF-normalised, **0 disagreements**.
Census today: **78 CRLF files under `scratch-codex/`**, plus 2 431 generated `SingleBlackEarly`
cells, 27 `artifact`, 15 at the repo root (2 551 total). CRLF in a frontier `.lean` remains a
standing audit hazard; the seven modules audited here are all LF (`crlf=0`).

### 2.3 Vocabulary (so no row is ambiguous)

* **printed** = a `#print axioms <name>` directive in *code* whose target resolves to a
  declaration in the same file. **Duplicate** directives are reported separately and never
  double-counted.
* **coverage** = printed `theorem`/`lemma` ÷ all `theorem`/`lemma`. The table shows the
  public-only ratio; the all-declarations ratio is printed too whenever it differs (`S87` 56/56
  vs 56/59, `S88` 3/3 vs 3/4 — the difference is `private` theorems, which Lean cannot print from
  outside).
* **def-as-result** = a `def`/`abbrev` whose declared result type is `Prop` or `Nat` (including
  `… → Prop` / `… → Nat`), bucketed by evidence: `printed`, `conclusion-head`, `in-statement`,
  `docstring-claim`, `unused`. Only `printed` and `conclusion-head` count as "used as a result".
  **A `Nat`-valued def can never be a result substitution** — a theorem's type must be a `Prop` —
  so for `Nat` defs the only way to masquerade is to be *printed*.
* **forbidden** = the brief's token list in **code**; prose mentions are reported separately and
  are not hits.
* **schema-inflation** severities: `explicit` (a `clear h` preceding any hypothesis-consuming
  tactic), `check` (named nowhere in the proof and no `omega`/`simp_all`/`assumption`/`linarith`
  present), `underscore` (`_`-prefixed, i.e. Lean's own "unused" convention), `implicit`
  (unnamed, but the proof does contain `omega`/`simp_all`/… which can consume it without naming
  it — reported and **not** called a defect), `info` (a non-hypothesis binder).

---

## 3. Master table — the seven round-25 modules

Columns: `theorem`+`lemma` (public in parentheses); `#print axioms` **raw grep → parsed →
distinct**; printed theorems; coverage on public theorems; `def`/`abbrev` with a `Prop`/`Nat`
result type (of which *used as a result*); forbidden tokens in code; CRLF line ends; md5 vs the
gate summaries.

| module | thm/lemma (pub) | #print (raw → parsed → distinct) | printed thms | coverage | Prop/Nat defs (as result) | forbidden | CRLF | md5 |
|---|---|---|---|---|---|---|---|---|
| `S87PrunedEnvelopeKernelNoWords.lean` | 59 (56) | 57 → 56 → **56** | 56 | **56/56** | 5 (2) | **0** | 0 | `3e8ba85f…` match |
| `S88SeamUnconditionalAttemptA.lean` | 4 (3) | 4 → 3 → **3** | 3 | **3/3** | 0 (0) | **0** | 0 | `f8d5e6bc…` match |
| `S89SeamCountingAttemptB.lean` | 6 (6) | 7 → 7 → **7** | 6 | **6/6** | 1 (1) | **0** | 0 | `4611cb2a…` match |
| `B147MidpointRefutationFamily.lean` | 31 (31) | 32 → 31 → **31** | 31 | **31/31** | 2 (1) | **0** | 0 | `97d1641f…` match |
| `A292WidthEightCutClassification.lean` | 17 (17) | 17 → 17 → **17** | 17 | **17/17** | 1 (1) | **0** | 0 | `bef20884…` match |
| `Round135RankUsedFiniteBound.lean` | 14 (14) | 29 → 28 → **14** | 14 | **14/14** | 3 (0) | **0** | 0 | `50b0525a…` match |
| `CaseI90SeventeenthFamilyExtend.lean` | 26 (26) | 10 → 10 → **10** | 9 | **9/26** | 1 (1) | **0** | 0 | `e784eed1…` match |
| **total** | **157 (153)** | **156 → 152 → 138** | **136** | **136/153 = 89%**, min **9/26** | **13 (6)** | **0** | **0** | **0 DRIFT** |

Reading the totals honestly: 136 of 157 `theorem`/`lemma` declarations are ever passed to
`#print axioms` (87%); 136/153 on the public ones (89%). The one structural gap is `CaseI90`
(**9/26 = 34.6%**): its 12 fine `case90_*` classes are printed **4** times (`E_b1_r4`, `W_b1_r4`,
`N_b1_r5`, `S_b1_r5` — "one member per class shape", as its own §5 says), its 6 `witness_*`
non-vacuity theorems **4** times, and 1 of its 8 `X90_r*`/`c90_r*` coefficient lemmas. Every
other file prints 100% of its theorems.

---

## 4. Per-file findings

### 4.1 `scratch-codex/persist-b/S87PrunedEnvelopeKernelNoWords.lean`

* 59 `theorem` (56 public + 3 `private`), 57 `def`, **56 printed = 56/56 public (56/59 all)**.
* `#print axioms`: 57 raw → 56 parsed (docstring line 104) → 56 distinct, no duplicates.
* **defs as results: 2 of 5.** `s87_no_consistent_word_18` (:2731) and
  `s87_no_consistent_word_20` (:2736) are `def … : Prop` and appear as the *conclusions* of
  `s87_no_consistent_word_{18,20}_of_complete` (:2743, :2749). That is legitimate: those theorems
  are conditional discharges (`hcomplete : s87_complete_18 → s87_no_consistent_word_18`), so the
  open obligation is an explicit hypothesis and the conclusion is the headline `Prop`. The other
  three (`survivorComplete`, `s87_complete_18/20`) are unprinted, mentioned only in prose that
  says **OPEN**. No `def` here is passed to `#print axioms`.
* forbidden: **0** in code; `native_decide` / `Lean.ofReduceBool` / `implemented_by` occur only in
  the trust-base paragraph (lines 100–102).
* schema-inflation: **0** (the 44 `s87_s*_inconsistent` leaves — 10 + 32 + 2 survivors — are
  `decide +kernel` / `rfl`; both `…_of_complete` theorems use their hypothesis).
* md5 `3e8ba85f…` **match** (round 25 and round 26). Axiom-free per gate: exactly **1** —
  `checkConsistentWord_eq_prunePrefix`.

### 4.2 `scratch-codex/persist-b/S88SeamUnconditionalAttemptA.lean`

* 4 `theorem` (3 public + 1 `private`), 0 `def`, **3 printed = 3/3 public (3/4 all)**.
* `#print axioms`: 4 raw → **3** parsed → 3 distinct; the 4th is the docstring sentence
  `` `#print axioms` for every public theorem is at the bottom ``. This is precisely the
  "`grep -c` over-counts a module whose docstring promises the audit" failure mode.
* defs as results: none (no `Prop`/`Nat` def at all).
* forbidden: **0** in code (the raw-grep hits are the trust-base paragraph, lines 69–70).
* schema-inflation: **0**.
* md5 `f8d5e6bc…` **match** (round 25, round 26).
* **Axiom-free per gate: 0** — all three theorems carry `[propext, Classical.choice, Quot.sound]`,
  including the honest negative `s88_seam_refuted_stdHighway`. The module's own claim ("`#print
  axioms` for every public theorem is at the bottom") is now true, 3/3; the unprintable
  declaration is the `private` helper `lower_en_gate_exists`.

### 4.3 `scratch-codex/persist-b/S89SeamCountingAttemptB.lean`

* 6 `theorem`, 1 `def`, **6 printed = 6/6**; **7 directives**, and the 7th targets a `def`:
  `#print axioms LangtonsAnt.S89.s89_seam_unconditional_open` (line 339), a `def … : Prop` whose
  own docstring says **OPEN**. **A gate line on a `def` is not a proved result**, and here the only
  axiom-free content beyond two numeral tables is that `def`.
* `#print axioms`: 7 raw → 7 parsed → 7 distinct.
* defs as results: **1 of 1**, by the strongest signal available (`printed`).
* forbidden: **0** in code; `sorry`/`axiom`/`opaque` appear only in prose.
* schema-inflation: **0** — and that is a behaviour change, not a blind spot: the round-24 guard
  hypothesis (`d` with `Nat.repeat (nextPhase P) d s₀ = e`) *is* consumed by the body, and
  `s89_layer_B1_phi_B1`'s implicit parameters `m`, `P` are used through `hm`/`hd` (the transitive
  `live` rule in §2.3 is what stops those being false positives).
* md5 `4611cb2a…` **match**; axiom-free names: `s89_decide_crosscheck_table`,
  `s89_arithmetic_witnesses` (both closed-numeral `decide`) and the `def` above.

### 4.4 `scratch-codex/persist-bprime/B147MidpointRefutationFamily.lean`

* 31 `theorem`, 5 `def`, 1 `structure`, **31 printed = 31/31**.
* `#print axioms`: 32 raw → **31** parsed → 31 distinct (the 32nd is prose at line 63).
* defs as results: **1 of 2** — `isRefutedPoint` (:92) is the conclusion of `refutedCore_sound`
  (:126) and `b147_refuted_at` (:358); that is intentional and the file says so ("`ConsistentWord`
  is carried in the statement, so this can never be vacuous"). `b147_midpoint_word_open` (:409) is
  unprinted and disclosed as OPEN.
* forbidden: **0** in code.
* schema-inflation: **0** — every hypothesis of `refutedCore_iff/sound`, `certifiedWord_consistent`,
  `b147_refuted_at`, `b147_highway_pow_refuted` is named in the proof.
* md5 `97d1641f…` **match**; the round-26 log repeats the round-25 log byte for byte (2 899 B).
* **Axiom-free per gate: 0 of 31.** Not one declaration is axiom-free — including the five `decide`
  leaves (`refutedCore_m2 … _phase9`), which report `[propext, Classical.choice, Quot.sound]`.
  Round 25's "`PASS`, 31/31" is a **coverage** statement; as an axiom-free statement it is 0/31.

### 4.5 `scratch-codex/persist-a-width/A292WidthEightCutClassification.lean`

* 17 `theorem`, 1 `abbrev`, 1 `def`, 1 `instance`, **17 printed = 17/17**.
* `#print axioms`: 17 raw → 17 parsed → 17 distinct (no duplicated block here — contrast
  `Round135`).
* defs as results: **1 of 1** — `abbrev n8CutVerdict … : Prop` (:64) is the conclusion of
  `allEightN8_cut_verdict` (:112) and `a292_n8_cut_classification_master` (:195). This is the
  *benign* shape: a reducible abbreviation of three decidable `CutAtM` conjuncts, discharged by the
  printed kernel certificate `allEightN8_cut_verdict_certificate` and lifted by the **proved**
  induction `all_true_of_list_all` (exactly the round-24 missing piece). It is never itself
  printed, so it is not counted as an axiom-free result.
* forbidden: **0** in code. schema-inflation: **0**.
* md5 `bef20884…` **match**; axiom-free names are the three kernel leaves
  `allEightN8_cut_verdict_certificate`, `n8_5_cut_one_M`, `n8_1_cut_three_M` — genuine kernel
  computations, i.e. the honest `[]` the docstring claims.

### 4.6 `scratch-codex/persist-c/Round135RankUsedFiniteBound.lean`

* 14 `theorem`, 3 `abbrev`, 2 `def`, **14 printed = 14/14** — but **28 directives for 14 names**:
  the whole `#print axioms` block appears **twice** (lines 408–421 and 427–440).
  `grep -c '#print axioms'` returns 28 and would have reported 200% coverage; a regex allowing a
  newline between the two words returns 29, because a docstring wraps `` `#print ``/`axioms`.
  The tool reports 28 parsed → **14 distinct**.
* defs as results: **0 of 3.** `undMult` is an `abbrev : Nat` (a function used *inside*
  inequalities, never a conclusion — and a `Nat` def cannot be a theorem conclusion at all);
  `r135_rank_envelope_unconditional_open` and `r135_rank_one_envelope_open` are `def … : Prop` that
  are **neither printed nor used as a conclusion**, and whose prose says "remains open" / "never
  asserted".
* forbidden: **0** in code.
* schema-inflation: **1 actionable + 4 implicit.**
  * Actionable: `r135_cap_three_value_rank_redundant` (:312) introduces its rank hypothesis as
    `_hr` and never uses it (`simpa [undMult] using Round126.undMult_le_three_of_le_twelve s N u v
    hN`) — the round-134 defect, now *documented* instead of hidden. The finding confirms the
    docstring rather than contradicting it.
  * The 4 `implicit` rows (`hr` in the four envelope theorems) are *not* defects: those proofs end
    in `omega`, which consumes `hr` without naming it. They are listed so nobody re-derives that by
    hand, and they are excluded from the actionable count.
* md5 `50b0525a…` **match** (round 25 and round 26).
* **Gate-log defect (gate side, not module side): §7.2 — the round-25 `.summary` for this file
  drops all 8 `does not depend on any axioms` rows that its own byte-identical `.lean.log` has.**
  Axiom-free names per the log: `r135_rank_{zero,one,two}_witness` (closed `decide`) and
  `r135_dichotomy_premise_not_from_rank` (a two-projection re-export from Round115).

### 4.7 `scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean`

* 26 `theorem`, 1 `def`, **10 directives, 9 of them theorems → 9/26 = 34.6%**.
* The 10th directive targets the **`def`**: `#print axioms pred90` (line 972), where
  `pred90 (t L : Int) : Direction → Prop` (:138) is the 72-class reachable-state table. **The only
  axiom-free name in this module's gate log is a definition** — a fact that "9/9 printed" or "1 AF"
  hides unless the declaration kind is joined in.
* defs as results: **1 of 1** — `pred90`, both `printed` *and* the conclusion head of all 12
  `case90_*` theorems. The content is in those 12 theorems
  (`pred90 … ∧ phi86 … = addPoint …`); the `def` itself has no mathematical content.
* forbidden: **0** in code.
* schema-inflation: **12 actionable + 22 implicit.**
  * **All 12 `case90_*` theorems (`clear hleg`) discard a stated hypothesis.** `hleg` is
    `0 ≤ (succPQ …).1 ∧ (succPQ …).1 ≤ cap86 t` and the proof runs `clear hleg` before `cases c`,
    so the leg-invariant conjunct is decoration in the statement — a *statement-level* finding.
  * the 22 `implicit` rows are `h3` (cleared after `omega` consumed it) and `h1`/`h2` in the eight
    `X90_r*`/`c90_r*` coefficient lemmas (used only through `omega`).
* md5 `e784eed1…` **match**. The 17 unprinted theorems are 7 of 8 `X90/c90`, 8 of 12 `case90_*`,
  2 of 6 `witness_*`.

---

## 5. What the gates actually bought: the 12 axiom-free names

Joined from the `.lean.log` (see §7.2 for why the log, not the summary) and resolved against the
declaration kind by this tool:

| file | axiom-free names | of which a `def` | of which a closed `decide` leaf | of which a re-export | proved statement with proof content |
|---|---|---|---|---|---|
| `S87` | 1 | 0 | 0 | 0 | 1 (`checkConsistentWord_eq_prunePrefix`) |
| `S88` | **0** | 0 | 0 | 0 | 0 |
| `S89` | 3 | **1** (`s89_seam_unconditional_open`) | 2 (closed-numeral tables) | 0 | 0 |
| `B147` | **0** | 0 | 0 | 0 | 0 |
| `A292` | 3 | 0 | 3 (kernel `List.all` tables) | 0 | 0 |
| `Round135` | 4 | 0 | 3 (closed-numeral witnesses) | 1 | 0 |
| `CaseI90` | 1 | **1** (`pred90`) | 0 | 0 | 0 |
| **total** | **12** | **2** | **8** | **1** | **1** |

Of the 12 "does not depend on any axioms" lines across the seven modules, **2 are a `def`** (the
`S89` OPEN marker and the `CaseI90` 72-class table), **8 are closed `decide` leaves** (numeral
arithmetic, or a kernel `List.all` table of concrete blocks) and **1 is a re-export**. Exactly **1**
is a proved statement with actual proof content, and two of the seven modules (`S88`, `B147`)
contribute **nothing** axiom-free at all. `EXIT=0` on a gate says the kernel checked the module; it
says nothing about axiom-freeness, and it definitely does not say the module proved something new
without axioms.

---

## 6. Self-check of the parser — four independent controls

### 6.1 Unit self-tests: 43 assertions, run on every invocation

`strip` (comment/string/docstring targets and prose tokens never counted), `crlf` (4 CRLF ends;
directive parsed through CRLF), `dupes` (3 directives / 2 distinct / duplicate flagged / numerator
not doubled), `endname` (nested namespace; name-matched `end Inner`; section frame popped by name;
a **non-matching `end NAME` reported**), `defprop` (Prop / Nat / binder-carrying defs inventoried; a
*printed* def is a result substitution; a `Nat` def is not), `unused` (a used `h` stays silent; an
unused `h` is flagged; `clear h` flagged; an `intro`-introduced unused name flagged), `forbidden`
(6 real hits, 0 from the docstring, the `axioms` of `#print axioms` never counted), plus a
nested-paren binder regression and offset preservation.

### 6.2 The gate's own output as an oracle: 14 / 14 agreements

For every module the tool compares its **parsed directive count** with the number of result lines in
the gate's `.lean.log` (`'Name' does not depend …` / `'Name' depends on axioms: […]`). All 14 logs
agree:

| file | parsed directives | gate-log result lines |
|---|---|---|
| `S87` | 56 | 56 |
| `S88` | 3 | 3 |
| `S89` | 7 | 7 |
| `B147` | 31 | 31 |
| `A292` | 17 | 17 |
| `Round135` | 28 | 28 |
| `CaseI90` | 10 | 10 |

That is the strongest available check on the print-coverage side: Lean itself emitted one result per
directive and the tool recovered exactly that set, in both rounds.

### 6.3 Live CRLF control: 37 frontier sources, 0 disagreements

`--crlf-control` parses every CRLF source under `scratch-codex/` twice — raw and with
`\r\n → \n` — and asserts identical `#print axioms` / distinct / `theorem` counts:

```
CRLF file                                                       crlf   raw  pars  dist LFpars  thms agree
A219Parity.lean                                                 607    32    32    32    32    53   yes
…
Structural37Q4.lean                                            4360     0     0     0     0    84   yes
files=37 disagreements=0
```

(Examples: `A219Parity.lean` 607 CRLF ends / 32 directives; `Round63Core.lean` 569 / 23;
`Structural38Q5A.lean` 5 387 / 0; `BP66Witness44.lean` 528 raw 27 → parsed 26, the docstring
mention dropped identically in both forms.)

### 6.4 The control the brief asked for — and a discrepancy that must be recorded, not smoothed

The brief proposed "`B147` 应有 7 条真 print 指令" as a known-answer control. **The measured value
is 31, not 7**, with three independent confirmations:

1. `#print axioms` directives in code: **31** (raw grep 32; line 63/64 are prose).
2. The gate's own log `research/gate-logs-2026-12-09-round2{5,6}/B147…lean.log` has **31** result
   lines (2 899 B), and the parser resolves all 31 to `theorem`s.
3. `research/CAMPAIGN_STATE.md`'s round-25 table itself records `B147 … 31 / 31`.

**7 is the correct figure for `S89SeamCountingAttemptB.lean`** (7 directives = 6 theorems + 1
`def`), which appears in the same round-25 row set — the likeliest explanation is a mis-attributed
figure in the briefing, not a parser difference. I flag it instead of quietly using 31, because a
control retro-fitted to the tool's own answer is not a control. The *replacement* controls are
§6.1–§6.3, and §6.2 is stronger than any hand count: its oracle is Lean, not this script.

---

## 7. Gate-side hazards found (in the gate machinery, not in the seven modules)

### 7.1 `forbidden_source=N` in the gate summary is a false-positive generator

`gate_md5_stable.sh` computes the counter with a raw grep over the **unstripped** file:

```
forbidden_source=$(grep -c 'sorryAx\|Lean.ofReduceBool\|^axiom \|^opaque \|native_decide\|implemented_by' "$SRC")
```

So every "trust base" paragraph that *denies* these tokens counts as a hit. Measured against this
audit's stripped-source scan:

| file | `forbidden_source` (round-25 summary) | real code hits |
|---|---|---|
| `S87` | 1 | 0 |
| `S88` | 2 | 0 |
| `S89` | 0 | 0 |
| `B147` | 2 | 0 |
| `A292` | 2 | 0 |
| `Round135` | 1 | 0 |
| `CaseI90` | 2 | 0 |
| **total** | **10** | **0** |

All 10 are lines such as ``no `native_decide`, no `Lean.ofReduceBool`, no `implemented_by` ``. The
counter is *anti-correlated* with reality on these files: the more carefully a module documents its
trust base, the more "forbidden" it looks. Recommendation: use the stripped-source scan (`forbidden`
in `--json`) and treat `forbidden=<n>` in a gate summary as uninformative until then.

### 7.2 The round-25 `Round135` `.summary` silently drops its axiom-free rows

Both rounds' `.lean.log` are byte-identical (2 908 B) and contain **4 distinct** axiom-free names
(8 rows, because the directive block is duplicated). The round-25 `.summary` (2 508 B) contains
**0** of them — only the axiom-*ful* rows survive:

```
$ diff round25/Round135…summary round26/Round135…summary
13a14,16
> '…r135_rank_zero_witness' does not depend on any axioms
> '…r135_rank_one_witness'  does not depend on any axioms
> '…r135_rank_two_witness'  does not depend on any axioms
14a18
> '…r135_dichotomy_premise_not_from_rank' does not depend on any axioms
    (… and the same four again for the duplicated block …)
```

A reader who joins a summary's `does not depend` rows gets `AF=0` for this file from round 25 and
`AF=4` from round 26, from the same log. **Read the `.lean.log`, not the `.summary`**; the tool
prints both and emits a `WARNING` whenever a summary carries fewer axiom-free rows than its log
(`--json`: `md5_check.af_row_loss`).

### 7.3 The round-26 gate directory was being written *during* this audit

At 01:50 local `round26/` held one 0-byte `S87…lean.log`; at 01:53 `B147…lean.log` was 0 bytes while
its siblings were populated; by 01:57 all seven summaries existed with **identical log sizes to
round 25** (S87 4 141 B, S88 322 B, S89 633 B, B147 2 899 B, A292 1 225 B, Round135 2 908 B,
CaseI90 955 B) and md5 `match` in both rounds. Two consequences:

* the md5-drift verdict is `match` for all seven in **both** rounds — no file moved between the
  round-25 gate and this run;
* a 0-byte `.lean.log` is the shape of a "0-second pseudo-verdict" (`CAMPAIGN_STATE.md` §P2). The
  tool now flags it explicitly (`<EMPTY GATE LOG: 0 bytes, the gate captured nothing>`) so a
  half-written gate cannot be read as a pass.

---

## 8. What this tool cannot see (do not quote a number past this line)

* It does not run Lean, does not read `.olean`, and never evaluates a goal. A `def … : Prop` whose
  body happens to be provable is still a `def`.
* `hypothesis-unused` is a **token** test. A hypothesis consumed by `omega`/`simp_all`/`assumption`
  without being named is reported but labelled `implicit` and excluded from the actionable count;
  conversely, a hypothesis named only inside a `simpa using` that ignores it would be missed.
* `clear h` is read **positionally**: a clear before any consuming tactic is `explicit`, one after is
  `implicit`. That is a heuristic about *where* the discard happens, not a semantic judgement.
* `docstring-claim` is block level: a comment block that mentions the def, uses a result word, and
  contains no OPEN marker. Prose that argues a result without any of those words is not detected.
  Result for these seven: **no** `def : Prop` is claimed in prose as a closed result — every OPEN
  marker is honestly labelled.
* md5 drift is only as good as the `.summary` files present; a module with no summary is reported as
  `no-gate-record`, never as "match". **Round 24 holds no record for any of these seven modules**
  (they are round-25 files), so `match` here means "unchanged since it was first gated
  (round 25)", not "unchanged since round 24".
* Local `def`s inside a `where` block would be counted as top level; none of the seven has one.

---

## 9. Verdict per file (mechanism only)

| file | coverage | gate line on a `def`? | def claimed as a result? | unused hypotheses | verdict |
|---|---|---|---|---|---|
| `S87` | 56/56 | no | 2 `def : Prop` used as **hypotheses** in conditional discharges (correct; prose says OPEN) | 0 | **clean** |
| `S88` | 3/3 | no | – | 0 | **clean**, but 0/3 axiom-free |
| `S89` | 6/6 | **yes** — `s89_seam_unconditional_open` | 1, and it is the OPEN marker | 0 | **clean, cosmetic gate defect**: the 7th `#print` buys a `def`, so "7/7" ≠ "7 proved results" |
| `B147` | 31/31 | no | 1 (`isRefutedPoint`, by design) | 0 | **clean**, but 0/31 axiom-free |
| `A292` | 17/17 | no | 1 `abbrev` in conclusions, with a proved lift | 0 | **clean** — the round-24 missing-lift defect is repaired |
| `Round135` | 14/14 | no | 0 (both open `Prop`s unprinted) | **1** (`_hr`, documented) | **clean**, plus the gate-summary defect of §7.2 |
| `CaseI90` | **9/26** | **yes** — `pred90`, the only AF name | 1 (`pred90`, in all 12 conclusions) | **12** (`clear hleg` in every `case90_*`) | **incomplete coverage + a decorative hypothesis**: the round-24 shape (`CaseI85`/`CaseI86`) replayed; the 4/12-by-shape print policy is the Lead's call, not a mechanical defect |

The one thing I would put in front of the Lead: `CaseI90` states `hleg`
(`0 ≤ (succPQ …).1 ∧ (succPQ …).1 ≤ cap86 t`, the **leg invariant** — the very property a
`phi86`-recursion is supposed to preserve) in all 12 fine-class theorems and then `clear hleg`
before splitting on `c`. The hypothesis is unused, so those 12 theorems say nothing about the cap,
and only 4 of the 12 are gated. That is the `Round134` `_hr` pattern one round later, in a
different lane.

---

## Appendix A — verbatim `python3 scripts/audit_round26.py` output

(Unedited. Actionable heuristic findings are listed in full; the `implicit` rows, which
are *not* called defects, are collapsed into one summary line per file.)

```

=== FILE  /root/langtonsant/scratch-codex/persist-b/S87PrunedEnvelopeKernelNoWords.lean
    md5=3e8ba85f7980e20e36e8281907c432f9 lines=2815 bytes=60717 crlf=0 lone_cr=0
    declarations: def=57  theorem=59
    theorem/lemma: 59 total (56 public, 3 private); printed 56 total, 56 public
    print coverage (public): 56/56
    #print axioms directives: 57 raw-grep, 56 parsed, 56 distinct
        private theorems (cannot be printed from outside): candidateGeom_congr, phaseOk_congr, all_congr
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: Lean.ofReduceBool, admit, axiom, implemented_by, native_decide, opaque, sorry, unsafe)
    def/abbrev with a Prop/Nat result type: 5
        line 259   survivorComplete                 def   : Prop                   Prop       printed=False used_as_result=False unused
                 (nearby prose discloses OPEN: not proved/open)
        line 2717  s87_complete_18                  def   : Prop                   Prop       printed=False used_as_result=False unused
                 (nearby prose discloses OPEN: open)
        line 2722  s87_complete_20                  def   : Prop                   Prop       printed=False used_as_result=False unused
                 (nearby prose discloses OPEN: open)
        line 2731  s87_no_consistent_word_18        def   : Prop                   Prop       printed=False used_as_result=True  ev=conclusion-head
                 in conclusion of: s87_no_consistent_word_18_of_complete:2743
        line 2736  s87_no_consistent_word_20        def   : Prop                   Prop       printed=False used_as_result=True  ev=conclusion-head
                 in conclusion of: s87_no_consistent_word_20_of_complete:2749
    schema-inflation heuristic (NOT a verdict): 0 actionable, 0 implicit, 0 info
    md5 drift: match
        research/gate-logs-2026-12-09-round25/S87PrunedEnvelopeKernelNoWords.summary md5_before=3e8ba85f7980e20e36e8281907c432f9  match
        research/gate-logs-2026-12-09-round26/S87PrunedEnvelopeKernelNoWords.summary md5_before=3e8ba85f7980e20e36e8281907c432f9  match
        log research/gate-logs-2026-12-09-round25/S87PrunedEnvelopeKernelNoWords.lean.log 4141 bytes, 56 row(s), 1 distinct AF name(s)   gate rows == parsed directives (56)
            axiom-free per gate: LangtonsAnt.S87.checkConsistentWord_eq_prunePrefix   [theorem]
        log research/gate-logs-2026-12-09-round26/S87PrunedEnvelopeKernelNoWords.lean.log 4141 bytes, 56 row(s), 1 distinct AF name(s)   gate rows == parsed directives (56)
            axiom-free per gate: LangtonsAnt.S87.checkConsistentWord_eq_prunePrefix   [theorem]

=== FILE  /root/langtonsant/scratch-codex/persist-b/S88SeamUnconditionalAttemptA.lean
    md5=f8d5e6bc0e8817182df7c85875e6f399 lines=240 bytes=11117 crlf=0 lone_cr=0
    declarations: theorem=4
    theorem/lemma: 4 total (3 public, 1 private); printed 3 total, 3 public
    print coverage (public): 3/3
    #print axioms directives: 4 raw-grep, 3 parsed, 3 distinct
        private theorems (cannot be printed from outside): lower_en_gate_exists
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: Lean.ofReduceBool, admit, axiom, implemented_by, native_decide, opaque, sorry, unsafe)
    def/abbrev with a Prop/Nat result type: 0
    schema-inflation heuristic (NOT a verdict): 0 actionable, 0 implicit, 0 info
    md5 drift: match
        research/gate-logs-2026-12-09-round25/S88SeamUnconditionalAttemptA.summary md5_before=f8d5e6bc0e8817182df7c85875e6f399  match
        research/gate-logs-2026-12-09-round26/S88SeamUnconditionalAttemptA.summary md5_before=f8d5e6bc0e8817182df7c85875e6f399  match
        log research/gate-logs-2026-12-09-round25/S88SeamUnconditionalAttemptA.lean.log 322 bytes, 3 row(s), 0 distinct AF name(s)   gate rows == parsed directives (3)
        log research/gate-logs-2026-12-09-round26/S88SeamUnconditionalAttemptA.lean.log 322 bytes, 3 row(s), 0 distinct AF name(s)   gate rows == parsed directives (3)

=== FILE  /root/langtonsant/scratch-codex/persist-b/S89SeamCountingAttemptB.lean
    md5=4611cb2a50cd22ec27c85608695d27e9 lines=339 bytes=17141 crlf=0 lone_cr=0
    declarations: def=1  theorem=6
    theorem/lemma: 6 total (6 public, 0 private); printed 6 total, 6 public
    print coverage (public): 6/6
    #print axioms directives: 7 raw-grep, 7 parsed, 7 distinct
        printed NON-theorem: line 339 LangtonsAnt.S89.s89_seam_unconditional_open -> def (a gate line on this is not a proved result)
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: axiom, opaque, sorry)
    def/abbrev with a Prop/Nat result type: 1
        line 263   s89_seam_unconditional_open      def   : Prop                   Prop       printed=True  used_as_result=True  ev=printed
    schema-inflation heuristic (NOT a verdict): 0 actionable, 0 implicit, 0 info
    md5 drift: match
        research/gate-logs-2026-12-09-round25/S89SeamCountingAttemptB.summary md5_before=4611cb2a50cd22ec27c85608695d27e9  match
        research/gate-logs-2026-12-09-round26/S89SeamCountingAttemptB.summary md5_before=4611cb2a50cd22ec27c85608695d27e9  match
        log research/gate-logs-2026-12-09-round25/S89SeamCountingAttemptB.lean.log 633 bytes, 7 row(s), 3 distinct AF name(s)   gate rows == parsed directives (7)
            axiom-free per gate: LangtonsAnt.S89.s89_decide_crosscheck_table          [theorem]
            axiom-free per gate: LangtonsAnt.S89.s89_arithmetic_witnesses             [theorem]
            axiom-free per gate: LangtonsAnt.S89.s89_seam_unconditional_open          [def]
        log research/gate-logs-2026-12-09-round26/S89SeamCountingAttemptB.lean.log 633 bytes, 7 row(s), 3 distinct AF name(s)   gate rows == parsed directives (7)
            axiom-free per gate: LangtonsAnt.S89.s89_decide_crosscheck_table          [theorem]
            axiom-free per gate: LangtonsAnt.S89.s89_arithmetic_witnesses             [theorem]
            axiom-free per gate: LangtonsAnt.S89.s89_seam_unconditional_open          [def]

=== FILE  /root/langtonsant/scratch-codex/persist-bprime/B147MidpointRefutationFamily.lean
    md5=97d1641f446d508546214f6e4c7f7ffb lines=448 bytes=21097 crlf=0 lone_cr=0
    declarations: def=5  structure=1  theorem=31
    theorem/lemma: 31 total (31 public, 0 private); printed 31 total, 31 public
    print coverage (public): 31/31
    #print axioms directives: 32 raw-grep, 31 parsed, 31 distinct
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: Lean.ofReduceBool, admit, axiom, implemented_by, native_decide, opaque, sorry, unsafe)
    def/abbrev with a Prop/Nat result type: 2
        line 92    isRefutedPoint                   def   : Prop                   Prop       printed=False used_as_result=True  ev=conclusion-head
                 in conclusion of: refutedCore_sound:126, b147_refuted_at:358
        line 409   b147_midpoint_word_open          def   : Prop                   Prop       printed=False used_as_result=False unused
                 (nearby prose discloses OPEN: remains open/open)
    schema-inflation heuristic (NOT a verdict): 0 actionable, 0 implicit, 0 info
    md5 drift: match
        research/gate-logs-2026-12-09-round25/B147MidpointRefutationFamily.summary md5_before=97d1641f446d508546214f6e4c7f7ffb  match
        research/gate-logs-2026-12-09-round26/B147MidpointRefutationFamily.summary md5_before=97d1641f446d508546214f6e4c7f7ffb  match
        log research/gate-logs-2026-12-09-round25/B147MidpointRefutationFamily.lean.log 2899 bytes, 31 row(s), 0 distinct AF name(s)   gate rows == parsed directives (31)
        log research/gate-logs-2026-12-09-round26/B147MidpointRefutationFamily.lean.log 2899 bytes, 31 row(s), 0 distinct AF name(s)   gate rows == parsed directives (31)

=== FILE  /root/langtonsant/scratch-codex/persist-a-width/A292WidthEightCutClassification.lean
    md5=bef20884350d0f1ccee7e27c876b2823 lines=245 bytes=11473 crlf=0 lone_cr=0
    declarations: abbrev=1  def=1  instance=1  theorem=17
    theorem/lemma: 17 total (17 public, 0 private); printed 17 total, 17 public
    print coverage (public): 17/17
    #print axioms directives: 17 raw-grep, 17 parsed, 17 distinct
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: Lean.ofReduceBool, axiom, implemented_by, native_decide, opaque, sorry, unsafe)
    def/abbrev with a Prop/Nat result type: 1
        line 64    n8CutVerdict                     abbrev: Prop                   Prop       printed=False used_as_result=True  ev=conclusion-head
                 in conclusion of: allEightN8_cut_verdict:112, a292_n8_cut_classification_master:195
    schema-inflation heuristic (NOT a verdict): 0 actionable, 0 implicit, 0 info
    md5 drift: match
        research/gate-logs-2026-12-09-round25/A292WidthEightCutClassification.summary md5_before=bef20884350d0f1ccee7e27c876b2823  match
        research/gate-logs-2026-12-09-round26/A292WidthEightCutClassification.summary md5_before=bef20884350d0f1ccee7e27c876b2823  match
        log research/gate-logs-2026-12-09-round25/A292WidthEightCutClassification.lean.log 1225 bytes, 17 row(s), 3 distinct AF name(s)   gate rows == parsed directives (17)
            axiom-free per gate: LangtonsAnt.A292.allEightN8_cut_verdict_certificate  [theorem]
            axiom-free per gate: LangtonsAnt.A292.n8_5_cut_one_M                      [theorem]
            axiom-free per gate: LangtonsAnt.A292.n8_1_cut_three_M                    [theorem]
        log research/gate-logs-2026-12-09-round26/A292WidthEightCutClassification.lean.log 1225 bytes, 17 row(s), 3 distinct AF name(s)   gate rows == parsed directives (17)
            axiom-free per gate: LangtonsAnt.A292.allEightN8_cut_verdict_certificate  [theorem]
            axiom-free per gate: LangtonsAnt.A292.n8_5_cut_one_M                      [theorem]
            axiom-free per gate: LangtonsAnt.A292.n8_1_cut_three_M                    [theorem]

=== FILE  /root/langtonsant/scratch-codex/persist-c/Round135RankUsedFiniteBound.lean
    md5=50b0525af27031c021ed93962e63e553 lines=440 bytes=22183 crlf=0 lone_cr=0
    declarations: abbrev=3  def=2  theorem=14
    theorem/lemma: 14 total (14 public, 0 private); printed 14 total, 14 public
    print coverage (public): 14/14
    #print axioms directives: 29 raw-grep, 28 parsed, 14 distinct
        DUPLICATE targets (a `grep -c` double-counts these): LangtonsAnt.Round135.r135_cap_three_value_rank_redundant, LangtonsAnt.Round135.r135_dichotomy_premise_not_from_rank, LangtonsAnt.Round135.r135_envelope_strictly_stronger_small_rank, LangtonsAnt.Round135.r135_rank_envelope_master, LangtonsAnt.Round135.r135_rank_one_envelope, LangtonsAnt.Round135.r135_rank_one_witness, LangtonsAnt.Round135.r135_rank_two_envelope, LangtonsAnt.Round135.r135_rank_two_witness, LangtonsAnt.Round135.r135_rank_undirected_envelope, LangtonsAnt.Round135.r135_rank_undirected_envelope_arithmetic, LangtonsAnt.Round135.r135_rank_undirected_envelope_dominated, LangtonsAnt.Round135.r135_rank_zero_envelope, LangtonsAnt.Round135.r135_rank_zero_or_horizon, LangtonsAnt.Round135.r135_rank_zero_witness
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: Lean.ofReduceBool, axiom, implemented_by, native_decide, opaque, sorry, unsafe)
    def/abbrev with a Prop/Nat result type: 3
        line 108   undMult                          abbrev: Nat                    Nat        printed=False used_as_result=False ev=conclusion-head
                 in conclusion of: r135_rank_undirected_envelope_dominated:135, r135_rank_undirected_envelope_arithmetic:151, r135_rank_undirected_envelope:171, r135_rank_zero_envelope:185, r135_rank_one_envelope:197, r135_rank_two_envelope:204
                 (nearby prose discloses OPEN: is open/never asserted/remains open)
        line 331   r135_rank_envelope_unconditional_open def   : Prop                   Prop       printed=False used_as_result=False unused
                 (nearby prose discloses OPEN: is open/never asserted/remains open)
        line 336   r135_rank_one_envelope_open      def   : Prop                   Prop       printed=False used_as_result=False unused
                 (nearby prose discloses OPEN: is open/never asserted/remains open)
    schema-inflation heuristic (NOT a verdict): 1 actionable, 4 implicit, 0 info
        line 312   r135_cap_three_value_rank_redundant _hr        intro-unused                                       [underscore] 
        + 4 implicit row(s) (unnamed in the proof, but it contains omega, which can consume a hypothesis without naming it):
          r135_rank_undirected_envelope_dominated:hr, r135_rank_undirected_envelope_arithmetic:hr, r135_rank_zero_envelope:hr, r135_rank_zero_or_horizon:hr
    md5 drift: match
        research/gate-logs-2026-12-09-round25/Round135RankUsedFiniteBound.summary md5_before=50b0525af27031c021ed93962e63e553  match
        research/gate-logs-2026-12-09-round26/Round135RankUsedFiniteBound.summary md5_before=50b0525af27031c021ed93962e63e553  match
        log research/gate-logs-2026-12-09-round25/Round135RankUsedFiniteBound.lean.log 2908 bytes, 22 row(s), 4 distinct AF name(s)   gate rows == parsed directives (28)
            axiom-free per gate: LangtonsAnt.Round135.r135_rank_zero_witness          [theorem]
            axiom-free per gate: LangtonsAnt.Round135.r135_rank_one_witness           [theorem]
            axiom-free per gate: LangtonsAnt.Round135.r135_rank_two_witness           [theorem]
            axiom-free per gate: LangtonsAnt.Round135.r135_dichotomy_premise_not_from_rank [theorem]
        log research/gate-logs-2026-12-09-round26/Round135RankUsedFiniteBound.lean.log 2908 bytes, 22 row(s), 4 distinct AF name(s)   gate rows == parsed directives (28)
            axiom-free per gate: LangtonsAnt.Round135.r135_rank_zero_witness          [theorem]
            axiom-free per gate: LangtonsAnt.Round135.r135_rank_one_witness           [theorem]
            axiom-free per gate: LangtonsAnt.Round135.r135_rank_two_witness           [theorem]
            axiom-free per gate: LangtonsAnt.Round135.r135_dichotomy_premise_not_from_rank [theorem]
        WARNING research/gate-logs-2026-12-09-round25/Round135RankUsedFiniteBound.summary carries 0 axiom-free row(s) but its .lean.log has 4 distinct axiom-free name(s) -> 4 LOST in the summary (prefer the .lean.log)

=== FILE  /root/langtonsant/scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean
    md5=e784eed1c730c6604c34558ba8ac1fe1 lines=984 bytes=67906 crlf=0 lone_cr=0
    declarations: def=1  theorem=26
    theorem/lemma: 26 total (26 public, 0 private); printed 9 total, 9 public
    print coverage (public): 9/26
    #print axioms directives: 10 raw-grep, 10 parsed, 10 distinct
        printed NON-theorem: line 972 pred90 -> def (a gate line on this is not a proved result)
        unprinted public theorems (17): X90_r4, c90_r4, X90_r5, c90_r5, X90_r6, c90_r6, c90_r7, case90_E_b1_r5, case90_E_b1_r6, case90_E_b1_r7, case90_W_b1_r5, case90_W_b1_r6, case90_W_b1_r7, case90_N_b1_r6
    forbidden tokens in CODE: 0
        (prose-only mentions, NOT code: Lean.ofReduceBool, axiom, implemented_by, native_decide, opaque, sorry, unsafe)
    def/abbrev with a Prop/Nat result type: 1
        line 138   pred90                           def   : Direction → Prop       Prop-valued function printed=True  used_as_result=True  ev=printed,conclusion-head
                 in conclusion of: case90_E_b1_r4:223, case90_E_b1_r5:280, case90_E_b1_r6:337, case90_E_b1_r7:394, case90_W_b1_r4:451, case90_W_b1_r5:508
    schema-inflation heuristic (NOT a verdict): 12 actionable, 22 implicit, 0 info
        line 223   case90_E_b1_r4                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 280   case90_E_b1_r5                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 337   case90_E_b1_r6                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 394   case90_E_b1_r7                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 451   case90_W_b1_r4                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 508   case90_W_b1_r5                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 565   case90_W_b1_r6                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 622   case90_W_b1_r7                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 679   case90_N_b1_r5                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 736   case90_N_b1_r6                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 793   case90_S_b1_r5                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        line 850   case90_S_b1_r6                     hleg       hypothesis-cleared  0 ≤ (succPQ (a86 t) (b86 t) (L [explicit] consumers=omega
        + 22 implicit row(s) (unnamed in the proof, but it contains omega, which can consume a hypothesis without naming it):
          X90_r4:h1, c90_r4:h1, X90_r5:h1, c90_r5:h1, X90_r6:h1, c90_r6:h1, X90_r7:h1, X90_r7:h2, c90_r7:h1, c90_r7:h2, case90_E_b1_r4:h3, case90_E_b1_r5:h3, case90_E_b1_r6:h3, case90_E_b1_r7:h3, case90_W_b1_r4:h3, case90_W_b1_r5:h3, case90_W_b1_r6:h3, case90_W_b1_r7:h3, case90_N_b1_r5:h3, case90_N_b1_r6:h3, case90_S_b1_r5:h3, case90_S_b1_r6:h3
    md5 drift: match
        research/gate-logs-2026-12-09-round25/CaseI90SeventeenthFamilyExtend.summary md5_before=e784eed1c730c6604c34558ba8ac1fe1  match
        research/gate-logs-2026-12-09-round26/CaseI90SeventeenthFamilyExtend.summary md5_before=e784eed1c730c6604c34558ba8ac1fe1  match
        log research/gate-logs-2026-12-09-round25/CaseI90SeventeenthFamilyExtend.lean.log 955 bytes, 10 row(s), 1 distinct AF name(s)   gate rows == parsed directives (10)
            axiom-free per gate: LangtonsAnt.CaseI90.pred90                           [def]
        log research/gate-logs-2026-12-09-round26/CaseI90SeventeenthFamilyExtend.lean.log 955 bytes, 10 row(s), 1 distinct AF name(s)   gate rows == parsed directives (10)
            axiom-free per gate: LangtonsAnt.CaseI90.pred90                           [def]

--- summary table (cov = printed/public theorem; dR = defs used as results; infl = actionable+implicit heuristic findings) ---
file                                         thms prnt      cov  dR forbid    infl   md5
S87PrunedEnvelopeKernelNoWords.lean            59   56    56/56   2      0     0+0 match
S88SeamUnconditionalAttemptA.lean               4    3      3/3   0      0     0+0 match
S89SeamCountingAttemptB.lean                    6    6      6/6   1      0     0+0 match
B147MidpointRefutationFamily.lean              31   31    31/31   1      0     0+0 match
A292WidthEightCutClassification.lean           17   17    17/17   1      0     0+0 match
Round135RankUsedFiniteBound.lean               14   14    14/14   0      0     1+4 match
CaseI90SeventeenthFamilyExtend.lean            26    9     9/26   1      0   12+22 match

```

## Appendix B — `--crlf-census` (head)

```
CRLF .lean sources: 2551 under ., scratch-codex
    by top-level path: {"SingleBlackEarly": 2431, "scratch-codex": 78, "artifact": 27, "(repo root)": 15}
    DiagonalMultipleLanes.lean                                               1547 CRLF line end(s)
    FastCell.lean                                                            142 CRLF line end(s)
```

---

F9: modules=7 print_coverage_min=9/26 forbidden=0 drift=0 defs=13

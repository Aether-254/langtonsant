LANE=F9 FILE=scripts/fam17_witness_census_round30.py

# ROUND 30 — lane F9: the `t = 5` mechanism as a CERTIFICATE, an all-72 exact census, and a fourth cross-check path

> **One-line result.** The sentence "the two classes need `t = 5` because `m86 4 = 0`" is now a
> certificate, not an observation: for **every** integer `t` in `4..200` (197 points, no sampling) exact
> arithmetic gives both offset-window counts and both clause solution counts, and
> **`(count = 0 and t >= 4) <=> t = 4` holds 197/197**; the derivation's every sub-clause is machine-checked
> as an equivalence over **121 154** `(t, o)` points with 0 disagreements. Over **all 72** clauses and all
> `t = 4..200`, the classes with an empty solution set are exactly `N/b3/B#18` and `W/b2/A_m-1#16`, at
> `t = 4` only, and they are exactly the inventory's two `t = 5` rows. The full 72-row inventory is
> **re-computed from scratch** (`INHABITED 72/72`, `WEAK 0`, `DEAD 0`, `CLAUSE_MATCH 72/72`,
> `THIRD_PATH 72/72`, plus a new `SOURCE_REPLAY 72/72` on 11 atoms of the parsed definitions), the new
> Front D witness `CaseI94ThirdFamilyWitness.lean` is cross-validated to **MATCH** at `(5, 79, false)`,
> Front B's `S103SurvivorPopcountParity.lean` is reported **NO-CENSUS-CLAIM** (it declares no `(t, L, c)`
> and cites no `case9X_*` class — it is a `P = 24` period-word module, not a family-17 witness),
> **`SELFTEST_PASS = 789/789`** (289 positive / 301 negative-control; round-28's 83 and round-29's 116
> re-run verbatim), **`CAUGHT = 284/284`** atom corruptions, **9/9 source mutations** caught, and two runs
> are **byte-identical** (609 lines, full stdout, `cmp` clean).

Two files written, and only these two: `scripts/fam17_witness_census_round30.py` (new) and this note. No
`.lean` edit, no `lake build`, no Lean invocation, no `git add/commit`, no network, no RNG, no writes.
`scripts/fam17_witness_census_round29.py` (md5 `d4bdce93…`) and `research/F9_ROUND29.md` (md5 `f954e906…`)
are imported/read **read-only** and unmodified; round 28's module is reached through them.

## 0. TIER statement (first, as always)

> **TIER: EVIDENCE.** External exact-integer computation, outside the Lean kernel: not a theorem, not
> `native_decide`, nothing added to the Lean trust base. **`cap86` is still BFS-derived evidence, NOT
> proved.** Every table row carries an `EVIDENCE` marker; an inhabitant found this way is **NOT a kernel
> `∃`** and must never be cited as one (§9). The two kernel facts this note *quotes* (`CaseI92`/`CaseI93`/
> `CaseI94` declare concrete `∃` witnesses) are those files' claims — this lane never runs Lean.

## 1. What is new, and the read-only proof (TIER: EVIDENCE)

Round 29 showed that `m86 4 = 0` collapses the offset window in both `t = 5` classes and checked the two
clauses on `t = 4..14`. Round 30 answers the questions that observation leaves open:

1. **Is `t = 4` the only such `t`, mechanically?** Yes — pointwise on `4..200`, plus the closed form
   `m86 t = t-4` (even `t`) / `t-3` (odd `t`), plus the algebraic reading that covers all `t >= 4` (§2).
2. **Is "exactly two classes" a statement about the mechanism or about the ordering?** It is about the
   mechanism, verified over **all 72** classes and **all** `t = 4..200`: the classes empty at `t = 4` are
   exactly the classes empty anywhere in `4..200`, and exactly the classes whose row carries `t = 5` (§3).
3. **Do round-30's new kernel witnesses agree with the census?** Front D (`CaseI94`, the `(5, 79, false)`
   class) — **MATCH**, re-derived independently; Front B (`S103`) — **no overlap to validate**, reported as
   such rather than counted as a pass (§5).
4. **Can the census be shown to fail?** Nine single-site source mutations, each with a stated non-zero
   number of failing rows, plus two mutations at the mechanism level (§6).

`--readonly-check` parses *this* script with `ast`:

```
open() sites: 2
  line 153   mode='rb' in slurp
  line 709   mode='r'  in audit_readonly30
non-read modes: 0
subprocess/socket/urllib/requests calls: 0
violations: 0 []        write/net modules imported: 0 []
imports: __future__, argparse, ast, hashlib, importlib.util, os, re, sys, time
cwd=/root/langtonsant  .py files in cwd: 0  shadowing collisions: []
modules loaded from the cwd: []
```

Two `open()` sites, both read-only (bytes for hashing, text for the AST audit); **0 spawn / 0 net / 0
write-module imports**. Round 29's and round 28's **independent** auditors are run on this file as second
and third opinions (both 0 violations), and all three facts are assertions in the suite (T12-analogues), so
a future edit that opens for writing fails the run instead of writing silently.

## 2. The mechanism certificate: `count = 0 and t >= 4  <=>  t = 4` (TIER: EVIDENCE)

`m86 t = 2*((t-1)/2) - 2` (parsed from the prefix module), `b = 8t-1`, `cap = cap86 t = 25t-3+m86 t`;
`o = L - k*b` is the offset. `|sol N|` / `|sol W|` are the **O(1)** exact solution counts from `solve_L`
(interval + parity, *not* a scan) — the ground truth the two closed-form counts are checked against.

```
   t    m86   closed (m+1)//2     m//2  exact N  exact W  zero marker
   4      0        0        0        0        0        0  YES  <== the UNIQUE zero
   5      2        2        1        1        1        1  no
   6      2        2        1        1        1        1  no
   7      4        4        2        2        2        2  no
   8      4        4        2        2        2        2  no
   9      6        6        3        3        3        3  no
  10      6        6        3        3        3        3  no
  11      8        8        4        4        4        4  no
  12      8        8        4        4        4        4  no
  ...  (every integer t = 13..200 is printed by the script; the grid repeats)
```

**Exhaustive pointwise checks — every integer in the window, no sampling:**

```
t range enumerated                      : 4 .. 200 (197 points)
m86 t == closed form (t-4 even, t-3 odd): 197/197
m86 t >= 0                              : 197/197
m86 t == parsed-from-source `m86 t`     : 197/197
(m86 t + 1)//2 == |N solution set|      : 197/197
m86 t // 2     == |W solution set|      : 197/197
(count = 0 and t >= 4) <=> (t = 4)      : 197/197
zero set of any of the four counts      : [4]
```

Those 197 points are **197 separate self-test assertions** (`MECH t=…`), one per `t`, each asserting
`m86 t == closed form == the parsed `m86` definition`, `CN == (m+1)//2 == |sol N|`, `CW == m//2 == |sol W|`.

**How "no other `t`" was established (counterexample search, stated exactly).**

1. **Forward, exhaustive.** Every integer `t` in `4..200` was evaluated; the predicate is a total function
   of `t`, so the enumeration has no gaps. This is a finite *verification over the stated window*
   (197 of 197 points), not a sample.
2. **Backward, exhaustive.** The set `{t in 4..200 : count(t) = 0}` was *collected*, not searched for one
   member: → `[4]`. A counterexample search with a known-witness would have to fail on a non-empty witness
   set; there is none.
3. **Beyond the window — corroboration, NOT the claim.** The closed form was evaluated at every
   `t` in `4..2000`; its zero set is still `[4]`.
4. **`t > 200` is UNVERIFIED at the pointwise level.** No enumeration was performed there and this note
   does not pretend otherwise. What *is* claimed for all `t >= 4` is the algebraic reading: writing
   `t = 2q` or `t = 2q+1`, Lean 4's Euclidean `/` on `Int` gives `(t-1)/2 = q-1` resp. `q`, hence
   `m86 t = t-4` resp. `t-3`, hence `m86 t = 0 ⟺ t = 4` and `m86 t >= 2` for `t >= 5`. That is a
   derivation machine-checked on `4..2000` — **TIER: EVIDENCE, not a kernel proof**.

### Why that forces `t = 5` for exactly these two classes (each sub-clause written out)

Every line below is machine-checked by the **121 154** rewrite points of the next paragraph.

* **STEP 1** `m86 t = 2*((t-1)/2) - 2` is always **even**; `m86 t = 0 ⟺ t = 4`; `m86 t >= 2` for `t >= 5`.
* **STEP 2 — `N/b3/B#18`**, clause verbatim from the `.lean` text:
  `k = 3 ∧ -3 - L + 25t <= 0 ∧ 3 - m + L - 25t <= 0 ∧ (1 + L + t) % 2 = 1`
  * band `k = 3` ⟺ `L >= 3b`; put `o := L - 3b >= 0`.
  * sub-clause 2: `-3 - L + 25t <= 0` ⟺ `L >= 25t-3`, and `25t-3-3b = t`, so **`o >= t`**.
  * sub-clause 3: `3 - m + L - 25t <= 0` ⟺ `L <= 25t-3+m`, and `25t-3+m-3b = t+m`, so **`o <= t+m`**
    (equivalently `L <= cap86 t` exactly — the clause's own bound *is* the cap).
  * sub-clause 4: `(1+L+t) % 2 = 1` ⟺ `L ≡ t (mod 2)`; `3b = 24t-3` is odd and `L = 3b+o`, so
    `L ≡ 1+o`, hence **`o ≡ t-1 (mod 2)`**.
  * **count** `#{o in [t, t+m] : o ≡ t-1 (mod 2)}`. `m` is even, so the interval holds `m+1` alternating
    offsets and the count is `(m+1)//2 = m//2 = m86 t / 2` — **zero iff `m86 t = 0`**.
  * `t = 4`: `m = 0`, `o = 4`, `L = 97 = cap86 4`, and `1+97+4 = 102` is even against an odd demand →
    **EMPTY**. `t = 5`: `m = 2`, `o` even in `[5,7]` → `o = 6`, `L = 3b+6 = 123`, inside
    `lo = 3b+t = 122` and `hi = 3b+t+m = cap86 5 = 124`.
* **STEP 3 — `W/b2/A_m-1#16`**, clause verbatim: `k = 2 ∧ -2 - L + 16t <= 0 ∧ 3 - m + L - 16t <= 0 ∧ L % 2 = 1`
  * band `k = 2` ⟺ `L >= 2b`; put `o := L - 2b >= 0`.
  * sub-clause 2: `-2 - L + 16t <= 0` ⟺ `L >= 16t-2`, and `16t-2-2b = 0`, so **`o >= 0`**.
  * sub-clause 3: `3 - m + L - 16t <= 0` ⟺ `L <= 16t-3+m`, and `16t-3+m-2b = m-1`, so **`o <= m-1`**.
  * sub-clause 4: `L % 2 = 1` and `2b` is even, so **`o` is odd**.
  * **count** `#{o in [0, m-1] : o odd} = m//2 = m86 t / 2` — **zero iff `m86 t = 0`**.
  * `t = 4`: `m-1 = -1`, the interval `[0, -1]` is **EMPTY**. `t = 5`: `o` odd in `[0,1]` → `o = 1`,
    `L = 2b+1 = 79`.
* **STEP 4** both counts are `m86 t / 2`, so **both** vanish at `t = 4` and at no other `t >= 4` (STEP 1);
  emptiness at `t = 4` is what forces the inventory's `t`-ascending scan to `t = 5`, and only these two
  classes are affected.
* **STEP 5** the converse, over **all 72** classes rather than these two: the exact solution set of every
  clause was computed for every `t = 4..200`; the classes empty at `t = 4` are exactly the classes whose
  row carries `t = 5` (§3). So "exactly two" is a property of the clauses, not of the scan order.

**Rewrite checks (this is what makes STEP 2/3 a check and not prose).** For each `t = 4..200` and each
offset `o` in the class's own band, the *source atoms* are evaluated and compared with the *rewritten*
condition: `121 154` points (`north 60 577`, `west 60 577`), **0 disagreements**. Teeth: shifting the
`o <= t+m` boundary by one produces **394** disagreements, and shifting `m86` by one moves the
certificate's zero set from `[4]` to `[4, 5, 6]` — the certificate can fail.

Cross-check of the reading against the parsed definitions: `m86 4 = 0`, `m86 5 = 2`, `cap86 4 = 97`,
`cap86 5 = 124`, `o86 5 123 = 6`, `o86 5 79 = 1`.

## 3. All 72 classes, all `t = 4..200`: the "exactly two" closure (TIER: EVIDENCE)

Each cell is the O(1) exact count of a clause's solution set inside `0 <= L <= cap86 t` (14 184 cells).

```
EMPTY AT t = 4  (exact arithmetic, inside the cap window): 2 ['N/b3/B#18', 'W/b2/A_m-1#16']
EMPTY AT t = 5                                          : 0
ALL (class, t) with zero solutions on t = 4..200        : [('N/b3/B#18', 4), ('W/b2/A_m-1#16', 4)]
first-non-empty-t distribution over 4..200              : {4: 70, 5: 2}
inventory t distribution                                : {4: 70, 5: 2}
{classes with t = 5} == {classes empty at t = 4}        : True
brute-force L-scan vs closed-form set, t = 4..40        : 2664 pairs, 0 disagreements
```

* The **only** zero cells in the whole `72 x 197` grid are the two `t = 4` ones. So no class needs
  `t > 5` either: for every other clause the solution set is non-empty at `t = 4` already.
* The two classes' counts grow like `m86 t / 2` (`1,1,2,2,3,3,…` from `t = 5`), asserted per class over
  `t = 4..200`; at `t = 5` the set is a **singleton** (`{123}` and `{79}`) — asserted, not assumed.
* The brute-force scan (every `L` in `[0, cap86 t]`, `t = 4..40`, 2 664 (class, t) pairs) agrees with the
  closed-form interval+parity set as a **set of L values**, so `solve_L`'s exactness is exercised, not
  believed (round 29 compared only the smallest member on 792 pairs).

## 4. The 72-row inventory, re-computed from scratch (TIER: EVIDENCE)

Not an increment: the table, the BFS reachability sets, the measured caps, the clause population counts,
the owner map and the inventory are all rebuilt in this run.

```
INHABITED=72/72   WEAK=0 []   DEAD=0
CLAUSE_MATCH=72/72   THIRD_PATH=72/72   CAUGHT=284/284 atoms
SOURCE_REPLAY=72/72 rows pass all 11 atoms of the parsed-definition replay
t distribution: t=4 -> 70 classes, t=5 -> [('N/b3/B#18', 123, True), ('W/b2/A_m-1#16', 79, False)]
```

`SOURCE_REPLAY` is this round's new per-row surface: 11 atoms (`P` params, `k` band, `o` offset,
`W` in-window, `V` `cap86` agrees with round-28's if-chain, `C` clause, `F` `phi86` vs the if-chain,
`S` successor, `L` legality, `D` `pred90` membership, `A` potential advance) recomputed from the
**parsed** `.lean` definitions. 72/72 rows pass all 11 with the unmutated source (§6).

Every row keeps its four round-28 confirmations (`C`/`H`/`B`/`S`, printed per row), and no `.lean` input
changed against the round-28 record (`CHANGED = 0`; round-29's provenance diff re-run and asserted).

## 5. FOURTH PATH: round-30's new `.lean` files, parsed and bound (TIER: EVIDENCE)

Round 28 confirmed each triple four ways; round 29 added a fifth surface from parsed definition bodies.
This lane starts from the **other direction**: it reads the new kernel-witness modules, extracts every
declared `(t, L, c)` (four textual patterns: `refine ⟨t, L, c, …`, a complete `⟨t, L, c⟩`, the equation
`(t, L, c) = (…)`, and `witness := (…)`), extracts every `case9X_*` reference, binds each claim to a census
row **by owning-theorem name** (falling back to exact triple equality), and then **re-derives** the claim's
five atoms from the parsed `a86/b86/m86/cap86/k86/o86/phi86/succPQ/turn/u34`. A missing file is
`PENDING`; a file with no census claim is `NO-CENSUS-CLAIM` — **neither is ever counted as a pass.**

```
OK  FRONT D  scratch-codex/persist-d/CaseI94ThirdFamilyWitness.lean
     md5-8 a8d864d9  lines 170  theorems 9  case-ish 9
     `case9X_*` split: owners 3 ['case91_E_b1_r1','case91_N_b3_B','case91_W_b2_A']
                       self 9 | obligations 1 ['case91_step_open'] | suspicious 0
     declared (t, L, c) claims: 2
       case94_W_b2_A_inhabited      triple=(5, 79, False)  bind=OWNER  row=W/b2/A_m-1#16 ((5,79,False))  -> MATCH
       case94_W_b2_A_class_witness  triple=(5, 79, False)  bind=OWNER  row=W/b2/A_m-1#16 ((5,79,False))  -> MATCH
       replay atoms: window=T fires=T succ_legal=T succ_in_pred90=T advance=T
       detail: a=44 b=39 cap=124 k=2 o=1 phi(5,79)=(-9,9)
               succ(79,.west,false)=(118,.north)  u34(north)=(0,1)  advance=(0,1)
     LITERAL modular identities re-derived here: 1 confirmed, 0 contradicted ['1 % 2 = 1']
     STATUS=MATCH

OK  FRONT B  scratch-codex/persist-b/S103SurvivorPopcountParity.lean
     md5-8 a066a87d  lines 236  theorems 14  case-ish 14
     `case9X_*` references: 0   declared (t, L, c) claims: 0
     LITERAL modular identities re-derived here: 5 confirmed, 0 contradicted
                                                ['24 % 4 = 0' x3, '24 % 2 = 0' x2]
     STATUS=NO-CENSUS-CLAIM

FOURTH_PATH: D=MATCH, B=NO-CENSUS-CLAIM
```

**Front D (`CaseI94`) — MATCH, and independently re-derived.** The file gives the *other* `t = 5` class its
kernel `∃` at `(5, 79, false)`; it is the third kernel inhabitant of family 17. Its prose witness check
(`o = 1`, `1 % 2 = 1`, `succPQ 44 39 (79, .west) false = (118, .north)`) is reproduced **here** by code that
never reads that prose: `o86 5 79 = 1`, `succPQ` → `(118, .north)`, `phi` advance `(0, 1) = u34 .north`,
`pred90 5 118 .north` true, `0 <= 118 <= cap86 5 = 124`. Two declared triples (the `inhabited` and the
`class_witness` form) both bind by owner to row `W/b2/A_m-1#16` and both equal it. Also mechanically
checked: no `case91_[ENWS]_*` reference in that file is missing from the census owner map (i.e. no
class-name typo), and the only non-class `case91_*` name it cites is the *assembly obligation*
`case91_step_open` — correctly classified as an obligation, not as a class.

**Front B (`S103`) — there is nothing of ours to validate, and it is reported that way.** The file is a
`P = 24` period-word module (`s103_heading_north_iff`, `s103_candidateGeom_popcount_even`, …): it declares
**no** `(t, L, c)` triple and cites **no** `case9X_*` theorem, so it cannot confirm or contradict a census
row. Rather than silently "passing" it, the script reports `NO-CENSUS-CLAIM` **and** does the one thing it
legitimately can: re-derives the file's **literal** modular identities externally (5 of them, 0
contradicted — `24 % 4 = 0`, `24 % 2 = 0`). Its theorems are *not* verified here; that is Front B's lane.

**PENDING semantics, and a measured mid-round event.** Front B's file did **not** exist when this lane
started: the first full run reported `B=PENDING`, and the *first* determinism `cmp` **failed** precisely
because the file landed between the two runs — the diff was exactly that one row flipping
`PENDING → NO-CENSUS-CLAIM`. That is the honest failure mode of a concurrent campaign, so it is recorded
rather than hidden: `PENDING` is a first-class state, and the byte-identity claim below is measured again on
the now-stable input set (`CaseI94` md5-8 `a8d864d9`, `S103` md5-8 `a066a87d`). If either file is rewritten,
the affected row changes and the claim becomes re-measurable, not silently stale.

Round 29's two modules remain bound and unchanged: `case92_E_b1_r1_{inhabited,class_witness}` →
`E/b1/r1#0 (4, 35, False)` MATCH; `case93_N_b3_B_{inhabited,class_witness}` → `N/b3/B#18 (5, 123, True)`
MATCH. Kernel-inhabited classes on today's bytes: **3/72**
`['E/b1/r1#0', 'N/b3/B#18', 'W/b2/A_m-1#16']` — corroboration of **3** rows, **not** a closure of the
other 69.

## 6. Mutation controls with teeth (TIER: EVIDENCE)

Each control is a single textual edit to ONE definition body, reparsed from the `.lean` text, then pushed
through the 11-atom row replay of all 72 rows. Counts are exact and deterministic.

| mutation of the source text | rows failing the replay (/72) | atoms hit |
|:--|--:|:--|
| `m86`: trailing `- 2` → `- 3` | **72** | A:1, C:11, D:11, F:72, L:1, V:72, W:1 |
| `cap86`: `25*t-3` → `25*t-4` | **72** | L:1, V:72, W:1 |
| `k86`: band cut `L ≤ 16*t-3` → `16*t-2` | **4** | A:4, C:2, D:2, k:2 |
| `o86`: offset `+ 1` | **72** | A:1, o:72 |
| `phi86`: X-component `+ 1` | **72** | F:72 |
| `X86`: run-3 boundary `3t` → `4t` | **12** | A:8, F:8 |
| `c86`: run-5 offset `5a` → `6a` | **12** | A:8, F:8 |
| `a86`: `9*t-1` → `9*t-2` | **72** | A:38, D:38, F:60, P:72, S:38 |
| `turn`: `d.left` → `d.right` | **18** | A:12, D:18, L:18, S:18 |

* Unmutated source: **0/72** rows fail — the replay is not trivially failing.
* Nine distinct sites, all different definitions (asserted), so no site is passed off twice as two controls.
* Each mutation's failure count is an **assertion** (`MUT … fails on exactly the recorded N rows`), not a
  printed number; a control that stopped being detectable would fail the suite.
* A mutation whose target text is absent from the body **raises** instead of silently doing nothing
  (asserted). Extra self-tests: the Lean expression parser rejects 6 malformed inputs, `def_block` raises
  for 3 absent definitions, a perturbed baseline hash and a perturbed witness triple are both caught.
* At the **mechanism** level, shifting `m86` by one moves the certificate's zero set from `[4]` to
  `[4, 5, 6]`: the headline statement of §2 is falsifiable, and the falsifier was run.

## 7. Determinism: full stdout, clean cwd, `cmp` clean (TIER: EVIDENCE)

```
cd /root/langtonsant
python3 scripts/fam17_witness_census_round30.py > a.txt     # 609 lines, 41 945 bytes
python3 scripts/fam17_witness_census_round30.py > b.txt
cmp a.txt b.txt   -> BYTE-IDENTICAL     md5(a)=md5(b)=2c5e658d4930efb2b86a6864124c7374
```

* The comparison is on the **complete** stdout, not a filtered excerpt; the only clock is the opt-in
  `--timing` line, which is off by default, and the output records **md5 + lines + theorem counts, not
  mtimes**, so nothing in it drifts with the calendar.
* **cwd hygiene is checked, and the run refuses to start otherwise.** `shadow_check()` lists the `.py`
  files in the cwd, intersects their stems with `sys.stdlib_module_names`, and verifies that every module
  this run imported was loaded from outside the cwd. Measured here: from `/root/langtonsant` there are **0**
  `.py` files and **0** collisions; from `/tmp` the script **refuses with exit 2** and names
  `['bisect', 'inspect', 'struct', 'trace']` — the round-29 trap (`/tmp/inspect.py` shadowing the stdlib and
  printing an ant trace on import) is now a hard gate instead of a footnote.
* Runtime ≈ 9 s (round-29's two suites re-run cost ≈ 6 s of it). Stdlib only, no `lake`, no Lean, no RNG.

## 8. SELFTEST_PASS and the corruption control (TIER: EVIDENCE)

* **`SELFTEST_PASS = 789/789`** = round-28's suite **re-run verbatim** on today's bytes (83) + round-29's
  suite **re-run verbatim** (116, on top of the 83) + **590 new** round-30 assertions: **289 positive /
  301 negative-control**. Nothing is printed before the suite passes; a failure raises instead of emitting a
  table.
* **`CAUGHT = 284/284`**: every atom of every one of the 72 clauses negated one at a time — each must flip
  that atom, leave every other atom's value alone, and stop the clause firing. 0 blind spots (284 separate
  negative assertions, plus the aggregate).
* Positive controls on this lane's own mechanisms: the certificate's zero set must be `[4]`, the rewrite
  check must have 0 disagreements and non-zero disagreements under a one-off shift, the mutation counts must
  equal their recorded values, the fourth path must not count `PENDING`/`NO-CENSUS-CLAIM` as a pass, and
  the read-only audit must be clean under three independent auditors.

## 9. What this census still cannot see (honest boundaries)

1. **`cap86` is still BFS-derived evidence, NOT proved.** The *definition* of `phi86` is kernel text; its
   advance on these 72 rows is evidence. A proof needs the drift/step lemma (`case91_step_open`), open.
2. **`INHABITED` rows are never a kernel `∃`.** 3 of 72 classes have a kernel inhabitant today
   (`E/b1/r1#0`, `N/b3/B#18`, `W/b2/A_m-1#16`, from `CaseI92`/`CaseI93`/`CaseI94`); for the other **69**
   the evidence is this census alone. Whether those `.olean`/`#print axioms` logs are trustworthy is a
   Lean-side claim this lane does not verify — it never runs Lean.
3. **`pred90`'s completeness for `t > 14` is still open.** Reachability here is BFS up to `cap86 t` on
   `t = 4..14`; the exactness of `pred90` is a finite-range empirical fact, not a theorem for all `t`.
4. **The mechanism statement is pointwise `4..200` only.** `t > 200` is **UNVERIFIED** pointwise; the
   all-`t >= 4` reading rests on the closed form, which is a derivation machine-checked on `4..2000` —
   TIER: EVIDENCE, not a kernel proof. The *clause census* (§3) stops at `t = 200` for the same reason.
5. **`t = 5` is still not canonical.** The inventory picks the lexicographically smallest `(t, L, c)`, so
   "70 classes first appear at `t = 4`" is about that ordering; §3 shows emptiness is a clause property,
   which is the strongest form of the claim available without a canonicity theorem.
6. **The mutation controls bound what a *typo* could hide.** An incorrect-but-self-consistent potential
   would pass all eleven replay atoms; the controls say nothing about malice, and `md5` is a change
   detector, not a commitment (`scratch-codex/` is untracked, so age evidence is mtime + hash + re-parse).
7. **The fourth path checks claims, not closures.** It re-derives a witness triple's atoms; it does not
   verify the new files' `∃`-statements, their proofs, or that `CaseI94`'s own hypotheses suffice — those
   are Front D's kernel claims. For Front B it verifies only literal modular arithmetic (5 identities) and
   reports `NO-CENSUS-CLAIM`; it does **not** touch `S103`'s `P = 24` content.
8. **Other lanes' files are read, not owned.** They may be rewritten at any moment; absence, mid-write and
   no-claim are reported states (`PENDING`, `PARSE_FAILED`, `NO-CENSUS-CLAIM`), and only declared triples
   are asserted against the census.
9. **Nothing here is kernel-checked** — no `∃`, no `decide`, no `omega`, no `.olean`: a spreadsheet.

## 10. TIER: EVIDENCE counts

```
mechanism rows (t = 4..200)          =   197   (m86 + the two counts, per point)
all-72 exact census cells (4..200)   = 14184   (one per class per t)
inventory rows                       =    72   (window + hleg are cap86-derived)
fourth-path file rows                =     2   (CaseI94 MATCH, S103 NO-CENSUS-CLAIM)
mutation control rows                =     9
TIER: EVIDENCE TOTAL                 = 14464 reported rows, 100% marked
kernel `∃` on disk for                =  3/72 classes (CaseI92/93/94; not verified here)
```

## 11. Files, and how to re-run

Written: `scripts/fam17_witness_census_round30.py` (new, stdlib only, md5 `b4496fa11790b186d52f000d952930f4`,
1 836 lines) and this note. Read-only: `scripts/fam17_witness_census_round29.py` (md5
`d4bdce934790e36f11bf8f4d4fd779b0`, imported, unmodified), `research/F9_ROUND29.md`, round 28's module and
report (reached through round 29), `research/F8_ROUND28.md`.

```
cd /root/langtonsant
python3 scripts/fam17_witness_census_round30.py             # full report (~9 s, 609 lines)
python3 scripts/fam17_witness_census_round30.py --quiet      # aggregates + diffs only
python3 scripts/fam17_witness_census_round30.py --selftest-only | --readonly-check | --timing
python3 scripts/fam17_witness_census_round30.py > a.txt; python3 scripts/fam17_witness_census_round30.py > b.txt; cmp a.txt b.txt
```

**Verdict line of the run:** `F9-30: SELFTEST_PASS=789/789 … INHABITED=72/72 CLAUSE_MATCH=72/72
THIRD_PATH=72/72 CAUGHT=284/284 … MECHANISM: window count = 0 and t >= 4 <=> t = 4 (pointwise 4..200;
t > 200 UNVERIFIED) … FOURTH_PATH: D=MATCH, B=NO-CENSUS-CLAIM … VERDICT=pass`.

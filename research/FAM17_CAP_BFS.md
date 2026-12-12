# ROUND 25 — lane F8 (probe lane): machine check of the family-17 depth cap

**Target claim.** `cap86 t = 25*t − 3 + m86 t`, `m86 t = 2*((t−1)/2) − 2`, for
`scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean` (seventeenth Case I family,
`q = 7`, `(a,b) = (9t−1, 8t−1)`).

**Question asked (Lead, round 24).** `cap86` is BFS-derived, but **no family-17 BFS scan
exists anywhere in the round-24 logs**. A sibling lane
(`CaseI90SeventeenthFamilyExtend`) is extending the class table on the assumption that
`cap86` is right. Reproduce or refute it by machine, before 52 Lean classes are built on it.

---

## 0. Verdict (headline)

> **VERDICT — COEFFICIENT CONFIRMED.** `cap86 t = 25t − 3 + m86 t` is reproduced exactly,
> by machine, for **every** `t = 4 … 20` (the module's declared domain `4 ≤ t`); no failure
> anywhere. **Trust grading: this is EXHAUSTIVE COMPUTATION OUTSIDE THE KERNEL — it is NOT a
> theorem.** It is a finite machine certificate (with an explicit witness per `t`), of exactly
> the kind round 24's `BP143` report was graded as. Nothing here is added to the Lean trust base.

For `t = 1, 2` — **outside** the module's hypothesis `4 ≤ t`, hence not a defect — the formula
is off by one (claim 20 vs true 21, claim 45 vs true 46). See §7.

Consequence for the sibling lane `CaseI90SeventeenthFamilyExtend`: **no change needed**; the
coefficient may be used.

---

## 1. The Lean definitions, quoted with line numbers

`scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean` (862 lines; read only, never
compiled or modified by this lane).

```
59  def a86 (t : Int) : Int := 9 * t - 1
60  def b86 (t : Int) : Int := 8 * t - 1
61  def m86 (t : Int) : Int := 2 * ((t - 1) / 2) - 2
62  def cap86 (t : Int) : Int := 25 * t - 3 + m86 t
```

```
65  def k86 (t L : Int) : Int :=
66    if L ≤ 8 * t - 2 then 0
67    else if L ≤ 16 * t - 3 then 1
68    else if L ≤ 24 * t - 4 then 2
69    else 3
72  def o86 (t L : Int) : Int := L - k86 t L * b86 t
```

```
76  def X86 (t k o : Int) : Int :=
77    if o ≤ m86 t + 1 then 8 * o - 8 * m86 t - 1
78    else if o ≤ t - 1 then (if k ≤ 1 then 8 * o - 8 * m86 t - 1 - b86 t else 8 * o - 8 * m86 t - 1)
79    else if o ≤ m86 t + 1 + t then 8 * o - 8 * m86 t - 1 - b86 t
80    else if o ≤ m86 t + 1 + 2 * t then 8 * o - 8 * m86 t - 1 - 2 * b86 t
81    else if o ≤ m86 t + 1 + 3 * t then 8 * o - 8 * m86 t - 1 - 3 * b86 t
82    else if o ≤ m86 t + 1 + 4 * t then 8 * o - 8 * m86 t - 1 - 4 * b86 t
83    else if o ≤ m86 t + 1 + 5 * t then 8 * o - 8 * m86 t - 1 - 5 * b86 t
84    else if o ≤ m86 t + 1 + 6 * t then 8 * o - 8 * m86 t - 1 - 6 * b86 t
85    else 8 * o - 8 * m86 t - 1 - 7 * b86 t
```

```
87  def c86 (t k o : Int) : Int :=
88    if o ≤ m86 t + 1 then -(9) * o + 9 * m86 t - 2
89    else if o ≤ t - 1 then (if k ≤ 1 then -(9) * o + 9 * m86 t - 2 + a86 t else -(9) * o + 9 * m86 t - 2)
90    else if o ≤ m86 t + 1 + t then -(9) * o + 9 * m86 t - 2 + a86 t
91    else if o ≤ m86 t + 1 + 2 * t then -(9) * o + 9 * m86 t - 2 + 2 * a86 t
92    else if o ≤ m86 t + 1 + 3 * t then -(9) * o + 9 * m86 t - 2 + 3 * a86 t
93    else if o ≤ m86 t + 1 + 4 * t then -(9) * o + 9 * m86 t - 2 + 4 * a86 t
94    else if o ≤ m86 t + 1 + 5 * t then -(9) * o + 9 * m86 t - 2 + 5 * a86 t
95    else if o ≤ m86 t + 1 + 6 * t then -(9) * o + 9 * m86 t - 2 + 6 * a86 t
96    else -(9) * o + 9 * m86 t - 2 + 7 * a86 t
```

```
98  def phi86 (t L : Int) : Point :=
99    (X86 t (k86 t L) (o86 t L), k86 t L + c86 t (k86 t L) (o86 t L))
```

```
271 def pred86 (t L : Int) : Direction → Prop
272   | .east => (eastClauses86 t L).any id = true
273   | .north => (northClauses86 t L).any id = true
274   | .west => (westClauses86 t L).any id = true
275   | .south => (southClauses86 t L).any id = true
```

```
287 theorem pred86_clause_count :
288     eastClauseCount86 + northClauseCount86 + westClauseCount86 + southClauseCount86 = 12 := by
289   decide
```

The single statement `cap86` actually feeds (both are **`def … : Prop`, i.e. OPEN**):

```
815 def caseI86_step_open : Prop :=
816   ∀ {t L : Int} {d : Direction} {c : Bool},
817     4 ≤ t →
818     0 ≤ (succPQ (a86 t) (b86 t) (L, d) c).1 →
819     (succPQ (a86 t) (b86 t) (L, d) c).1 ≤ cap86 t →
820     pred86 t L d →
821     pred86 t (succPQ (a86 t) (b86 t) (L, d) c).1 (succPQ (a86 t) (b86 t) (L, d) c).2 ∧
822       phi86 t (succPQ (a86 t) (b86 t) (L, d) c).1 =
823         addPoint (phi86 t L) (u34 (turn c d))

826 def caseI86_no_drift_open : Prop :=
827   ∀ {t : Int} {P : Nat} {w : Nat → Bool} {M : Int} {n0 : Nat} {H : Int},
828     4 ≤ t → H ≤ cap86 t →
      …
834     (∀ m, M - H ≤ lvl (9*t-1) (8*t-1) (wordPos w m)) → False

837 def caseI86_q7_full_linear_excess_open : Prop :=
      …
843     25 * t - 4 + 2 * ((t - 1) / 2) ≤ H
```

The supporting track model (imported, unchanged): `Structural29.lvl`, `Structural34Q1.succPQ`,
`Structural34Q1.u34`, and `LangtonsAnt.turn` (black ⇒ left, white ⇒ right).

**Internal consistency datum (checked as a self-test, `S9b`).** For every `t`,

```
cap86 t + 1  =  25*t − 4 + 2*((t−1)/2)
```

i.e. the module's own open excess bound (line 843) is exactly `cap86 t + 1`, and line 828
consumes `cap86 t` as the *depth cap* (`H ≤ cap86 t → False`). So `cap86` is a **depth cap**,
not the coefficient of `H` itself. The same shift holds for the two sibling families
(`cap84 t + 1 = 22t − 4 + 2*((t−1)/2)`, family 16; `cap82 t + 1 = 19t − 4 + 2*((t−1)/2)`,
family 15).

---

## 2. What "depth cap" means, and what was computed

Model (`Structural29` / `Structural34Q1`, exactly as used by `case1_excess_probe.py` and
`caseI82_q5_certificate.py`):

* drift `v = (b, −a)`; level `lvl a b (x,y) = a*x + b*y`, so `lvl v = 0`;
* a state is `(L, d)`: `L` = level above the window floor, `d` a heading (`E,N,W,S`);
  level steps `lam(E)=+a, lam(N)=+b, lam(W)=−a, lam(S)=−b`;
  colour `c` (`False` white ⇒ turn right, `True` black ⇒ turn left) gives the successor
  `(L + lam (turn c d), turn c d)`;
* the depth-`H` graph is the **forward closure from the root `(H, E)`** of the states with
  `0 ≤ L ≤ H`.

A **level potential at depth `H`** is a map `Ψ : level → ℤ×ℤ` with

```
Ψ(L') = Ψ(L) + u(d')     for every reachable (L,d), colour c, legal successor (L', d'),
u(E)=(1,0)  u(N)=(0,1)  u(W)=(−1,0)  u(S)=(0,−1)      (Structural34Q1.u34)
```

This is verbatim the potential half of `caseI86_step_open` (lines 821–823); note `phi86`
depends on the **level only**, so `Ψ` is the right object. Existence is downward closed in
`H` (a potential at depth `F` restricts to every `H ≤ F`), so

```
cap_bfs(a,b) = max { H : the depth-H graph admits an exact level potential }
```

is a well-defined threshold, and `H ≥ cap_bfs + 1` is what `no_drift_of_potential` would then
supply. **The claim under test is `cap_bfs(9t−1, 8t−1) = 25t − 3 + m86 t`.**

### Four independent decision procedures (`scripts/fam17_cap_bfs.py`)

| id | method | used for |
| :-- | :-- | :-- |
| **A** | directed level labelling (BFS) from the root level `H`, on **reachable** levels only | the definition; all `t` |
| **C** | directed **state**-level BFS in the shape of `caseI82_q5_certificate.point_potential` (different code path) | cross-check `t = 4..10`, both families |
| **L** | **exact linear algebra** (`ℚ` Gaussian elimination on the full sparse constraint system, every legal edge out of every reachable state) — no graph traversal at all | brute-force leg, `t = 4..8` (and 15/16) |
| **U** | *wrong-but-tempting*: undirected, "every cycle of the window graph has zero displacement" (weighted union-find) | only to show it does **not** reproduce the accepted coefficients |

The scan runs `H` upward from `a + 2b − 1` (where a potential always exists, `CaseI43`) and
**stops at the first depth with no potential**; the failing side is additionally re-checked to
stay failing for 6 further values of `H` (monotonicity).

Each row of the output also carries a **verified obstruction**: at `H = cap + 1` the script
extracts `path1 : root → L`, one legal step `L → L'`, `path2 : root → L'` and re-checks —
independently of how they were found — that every step is a legal in-window successor and that
`s2 − s1 − u ≠ (0,0)`. Such a triple makes any level potential impossible
(`Ψ(L') = Ψ(root)+s2` and `Ψ(L') = Ψ(L)+u = Ψ(root)+s1+u` cannot both hold). So the extremality
is certified by a witness, not merely by "the search found nothing".

---

## 3. Positive controls (the load-bearing part)

Two **already-accepted** coefficients were re-derived with the *same* code, only the family
constants changed.

**Family 16 (`q = 6`), `(a,b) = (8t−1, 7t−1)`, accepted `cap84 t = 22t−3+m84 t`**
(`CaseI84SixteenthFamilyPrefix.lean` lines 58–61, extended in `CaseI85…`, gated round 24):

| t | a | b | a+2b | m84 | cap84 (accepted) | BFS cap | match |
| --: | --: | --: | --: | --: | --: | --: | :-- |
| 4 | 31 | 27 | 85 | 0 | **85** | **85** | YES |
| 5 | 39 | 34 | 107 | 2 | 109 | 109 | YES |
| 6 | 47 | 41 | 129 | 2 | 131 | 131 | YES |
| 7 | 55 | 48 | 151 | 4 | 155 | 155 | YES |
| 8 | 63 | 55 | 173 | 4 | 177 | 177 | YES |
| 9 | 71 | 62 | 195 | 6 | 201 | 201 | YES |
| 10 | 79 | 69 | 217 | 6 | 223 | 223 | YES |
| 11 | 87 | 76 | 239 | 8 | 247 | 247 | YES |
| 12 | 95 | 83 | 261 | 8 | 269 | 269 | YES |

**Family 15 (`q = 5`), `(a,b) = (7t−1, 6t−1)`, `cap82 t = 19t−3+m82 t`** — this one is not
merely accepted but **proved at the kernel** (`CaseI82Fam14ClosureCaseSplit.lean:3506`,
`caseI82_fam14_full_linear_excess`):

| t | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| cap82 (proved) | 73 | 94 | 113 | 134 | 153 | 174 | 193 | 214 | 233 |
| BFS cap | 73 | 94 | 113 | 134 | 153 | 174 | 193 | 214 | 233 |
| match | YES | YES | YES | YES | YES | YES | YES | YES | YES |

**The controls discriminate a real ambiguity.** The undirected convention (U) — "every cycle
of the whole window graph has zero displacement" — is strictly stronger and gives a strictly
**smaller** cap: it first fails at `H = 84` (family 16, `t=4`), `H = 72` (family 15, `t=4`) and
`H = 96` (family 17, `t=4`), i.e. **2 below** the accepted 85 / 73 / 97. Only the directed,
from-the-root convention (the quantifier structure of `caseI86_step_open` and of
`caseI82_q5_certificate.point_potential`) reproduces both accepted coefficients. Had this lane
silently used (U), it would have "refuted" `cap84` and `cap82` — both of which are already in
the kernel. The control therefore tests the model, not just the arithmetic.

---

## 4. Family 17 — per-`t` table (the deliverable)

`(a,b) = (9t−1, 8t−1)`, claim `cap86 t = 25t − 3 + m86 t`. `E_obs = cap_bfs + 1 − (a+2b)` is
the same "excess over the `CaseI43` base bound" quantity used by `case1_excess_probe.py`.

| t | a | b | a+2b | m86 | cap86 (claim) | **BFS cap** | match | E_obs | first failing H | obstruction |
| --: | --: | --: | --: | --: | --: | --: | :-- | --: | --: | :-- |
| 1 | 8 | 7 | 22 | −2 | 20 | 21 | **NO** | 0 | 22 | verified |
| 2 | 17 | 15 | 47 | −2 | 45 | 46 | **NO** | 0 | 47 | verified |
| 3 | 26 | 23 | 72 | 0 | 72 | 72 | YES | 1 | 73 | verified |
| 4 | 35 | 31 | 97 | 0 | **97** | **97** | YES | 1 | 98 | verified |
| 5 | 44 | 39 | 122 | 2 | **124** | **124** | YES | 3 | 125 | verified |
| 6 | 53 | 47 | 147 | 2 | 149 | 149 | YES | 3 | 150 | verified |
| 7 | 62 | 55 | 172 | 4 | 176 | 176 | YES | 5 | 177 | verified |
| 8 | 71 | 63 | 197 | 4 | 201 | 201 | YES | 5 | 202 | verified |
| 9 | 80 | 71 | 222 | 6 | 228 | 228 | YES | 7 | 229 | verified |
| 10 | 89 | 79 | 247 | 6 | 253 | 253 | YES | 7 | 254 | verified |
| 11 | 98 | 87 | 272 | 8 | 280 | 280 | YES | 9 | 281 | verified |
| 12 | 107 | 95 | 297 | 8 | 305 | 305 | YES | 9 | 306 | verified |

Extended (extra confidence, same run):

| t | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| --: | --: | --: | --: | --: | --: | --: | --: | --: |
| cap86 (claim) | 332 | 357 | 384 | 409 | 436 | 461 | 488 | 513 |
| BFS cap | 332 | 357 | 384 | 409 | 436 | 461 | 488 | 513 |
| match | YES | YES | YES | YES | YES | YES | YES | YES |

`E_obs` tracks `m86 + 1` in every row, i.e. the observed potential-method excess is
`m86 t` above `a+2b` exactly, and `cap86 t + 1` — not `cap86 t` — is the coefficient of `H`,
consistent with line 843.

Run on `t = 4..20`: **17/17 rows match** (0 failures on the declared domain).

### The strongest per-`t` agreement found

At `H = cap86 t` the literal transcription of `phi86` (X86/c86/k86/o86, line 59–99) is
**pointwise identical** to the BFS-forced level potential on *every* reachable level, with the
root normalisation `phi86 t (cap86 t) = (0,0)` (checked for `t = 4..20`):

| t | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| reachable states at `H = cap86 t` | 96 | 166 | 166 | 236 | 236 | 306 | 306 | 376 | 376 |
| `phi86` mismatches vs BFS potential | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

So `cap86` is not just *a* depth cap: the Lean staircase is the exact potential there, which is
what the 52 planned classes need.

---

## 5. Literal-predicate validation (brute force, small `t`)

Following round 24's `bp143_census.py` pattern — transcribe the Lean predicate literally and
decide it exhaustively on the enumerable domain, then cross-check the fast method against it:

1. **`caseI86_step_open` potential half, exhaustively.** For `t = 4..10`, at `H = cap86 t`, the
   script enumerates **all** reachable states `(L,d)` and both colours
   (**2 228 `(state, colour)` pairs**) and evaluates the Lean conclusion literally as
   `phi86 t L' = phi86 t L + u34 d'`, plus `phi86 t L' = Ψ(L')`. **0 violations.**
2. **`pred86` clause table, literally.** 3+3+3+3 = 12 clauses (mirrors
   `pred86_clause_count`, line 287), and each clause is re-derived as
   `k86 t L = 1 ∧ j*t ≤ o ∧ o ≤ m86 t + 1 + j*t` over all `L` in `[0, 25t)` — **0 mismatches**.
3. **Exact linear algebra (method L), brute force.** 37 fully independent solves of the whole
   sparse constraint system over `ℚ` for families 17/16/15 at `H ∈ {a+2b−1, cap−1, cap, cap+1}` —
   every verdict agrees with method A.
4. **Method C** (state-level BFS, independent code path) agrees with method A on every `H`
   tested, for both families.

---

## 6. Honest incompleteness datum: `pred86` is a PREFIX table

`pred86` (lines 234–275) covers only **band 1, runs 1–4** — the module's own header says so and
`pred86_clause_count` is "COUNTING, NOT completeness". Census at `H = cap86 t`:

| t | H | reachable states | distinct levels | states inside `pred86` |
| --: | --: | --: | --: | --: |
| 4 | 97 | 96 | 73 | 12 |
| 5 | 124 | 166 | 125 | 24 |
| 6 | 149 | 166 | 125 | 24 |
| 7 | 176 | 236 | 177 | 36 |
| 8 | 201 | 236 | 177 | 36 |
| 9 | 228 | 306 | 229 | 48 |
| 10 | 253 | 306 | 229 | 48 |

So the 12 prefix clauses are nowhere near a cover (12 of 96 states at `t = 4`; the root itself
sits in band 3). The 52-class extension must supply the remaining classes — this lane's number
does not shorten that work, it only removes the coefficient risk.

---

## 7. The `t = 1, 2` note (outside the module's domain)

The module's docstring and every lemma assume `4 ≤ t`. For completeness the scan was also run
below that:

* `t = 1` (`a,b = 8,7`): claim 20, true cap 21 (fails at 22).
* `t = 2` (`a,b = 17,15`): claim 45, true cap 46 (fails at 47).
* `t = 3` (`a,b = 26,23`): claim 72, true cap 72 — matches.

`m86 1 = m86 2 = −2` drives `cap86` below `a+2b`, where no potential exists. Since no Lean
statement in the tree uses `cap86` at `t < 4` (`4 ≤ t` appears in every hypothesis), **this is a
domain boundary, not a defect**; flagged so nobody quotes `cap86` for `t ≤ 2`. Also note
`q = b div t = 7` only for `t ≥ 2` with `r = b − q*t = t−1` requiring `t ≥ 2`; the family
identification itself is a `t ≥ 2` statement while the Lean lemmas start at `t = 4`.

---

## 8. Trust boundary — what this does NOT establish

* This is **exhaustive computation outside the kernel**. It is *not* a theorem, *not*
  `native_decide`, and it adds **nothing** to the Lean trust base. A confirmed table for
  `t ≤ 20` says nothing about `t > 20`; the general-`t` statement remains unproved.
* It confirms the **coefficient** `cap86 t`, and (strongly) that `phi86` is the exact potential
  at that depth. It does **not** prove `caseI86_step_open`, `caseI86_no_drift_open`, or
  `caseI86_q7_full_linear_excess_open` — all three remain OPEN `def … : Prop` in the module.
* The depth cap is a statement about the *potential method*'s reach; it is a lower bound
  mechanism for `H`. It does not claim that a family-17 highway of range exactly `cap86 t + 1`
  exists.
* No `.lean` file was written, edited or compiled; `lake build` was **not** run. Only the two
  files named in §10 were created.

---

## 9. Reproduction, runtime, self-test count

```
cd /root/langtonsant
python3 scripts/fam17_cap_bfs.py                # full run: self-tests + all tables
python3 scripts/fam17_cap_bfs.py --skip-selftest --quiet
python3 scripts/fam17_cap_bfs.py --tmax 16      # shorter table
```

* runtime: **≈2.5 s** wall on one core (2.2–3.1 s over repeated runs; 1832 self-tests +
  17 family-17 rows in the main table + 8 extended rows + 2 control tables)
* self-tests: **1832 / 1832 PASS** (raise on the first failure; nothing is printed before they
  pass)
* exhaustive literal `(state, colour)` pairs: **2 228**
* exact-linear brute-force solves: **37**
* determinism: byte-identical output across runs except the printed runtime line; no sampling,
  no RNG, no network, stdlib only (`argparse`, `sys`, `time`, `collections`, `fractions`)

Self-test coverage: Lean `Int` division mirror (13 quoted cases + remainder range + floor
agreement on the `m86` domain); `m86_even` / `m86_nonneg` / `m86_le` and the `m84` analogues;
`turn` = black-left and left/right inverse rotations; 8 `succPQ` facts quoted verbatim in the
`hsuc : … := rfl` lines of the 12 `case86_*` lemmas; `k86` cuts vs `k86_r0/r1/r2/r3` on the
whole line for `t = 4..30`; all eight `X86`/`c86` runs plus the `o ≤ t−1` `k ≤ 1` special case;
`pred86` clause count/table; root normalisation `phi86 t (cap86 t) = (0,0)` and band-3
membership for `t = 4..20`; `cap86 t + 1 = 25t−4+2*((t−1)/2)` (and the 15/16 analogues) for
`t = 4..40`; methods A/C/L agreement; potential existence at `a+2b−1`; the exhaustive literal
step check; **both positive controls** (`cap84` for `t = 4..12`, `cap82` for `t = 4..12`).

---

## 10. Files

Created (only these two):

* `scripts/fam17_cap_bfs.py` — 1103 lines, md5 `81785a8a040c62a09f2d6da395b50d04`
* `research/FAM17_CAP_BFS.md` — this report

Nothing else was created, edited or compiled. `scripts/bp143_census.py` and every existing
`research/*.md` were opened read-only (style model only).

# ROUND 27 — Lane P4 (Front A): block concatenation / append composition

**File:** `scratch-codex/persist-a-width/A294BlockAppendCertificate.lean`
**Report:** `research/ROUND27_P4.md`

## 1. Gate summary (mechanical)

| item | value |
| :--- | :--- |
| file | `scratch-codex/persist-a-width/A294BlockAppendCertificate.lean` |
| md5 (before) | `1b69dcd94cd3bf7b6be63d125cdf59db` |
| md5 (after)  | `1b69dcd94cd3bf7b6be63d125cdf59db` |
| md5 before == after | **YES** |
| lines | 344 |
| wall time | 190.253 s (dominated by the global 2-slot `lean` flock; ~1 s CPU) |
| gate EXIT | **0** |
| error lines | **0** (log is pure `#print axioms` output) |
| `#print axioms` printed / total theorems | **22 / 22** |
| forbidden markers in `.lean` | none (`sorry`/`axiom`/`native_decide`/`Lean.ofReduceBool`/`unsafe`/`Classical.choice` appear only inside `0 …` doc text) |

Gate command run from the file's directory with the specified `LEAN_PATH` and
`/usr/local/bin/lean -M1536 -DwarningAsError=true -o A294BlockAppendCertificate.olean
A294BlockAppendCertificate.lean` (full output in
`scratch-codex/persist-a-width/A294BlockAppendCertificate.lean.log`).

## 2. Per-theorem axiom table (printed / total = 22 / 22)

Every theorem reports a subset of `{propext, Quot.sound}`; **no** theorem uses
`Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or any custom axiom.  All 22
are therefore inside the allowed set `{propext, Classical.choice, Quot.sound}`.

| # | theorem | axioms |
| :- | :--- | :--- |
| 1 | `concatAll_nil` | `[]` |
| 2 | `concatAll_singleton` | `[propext]` |
| 3 | `appBlock_assoc` | `[propext]` |
| 4 | `concatAll_append` | `[propext]` |
| 5 | `halfWidth_of_matchAt` | `[propext, Quot.sound]` |
| 6 | `matchAt_appBlock` | `[propext, Quot.sound]` |
| 7 | `spinCompatible_appBlock` | `[propext, Quot.sound]` |
| 8 | `cutAtM_seam` | `[propext, Quot.sound]` |
| 9 | `noCutBelow_five_iff_n10CutVerdict` | `[propext, Quot.sound]` |
| 10 | `cutFree_implies_noCutBelow_five` | `[]` |
| 11 | `cf10_1_matched` | `[propext]` |
| 12 | `cf10_2_matched` | `[propext]` |
| 13 | `cf10_1_cut_free` | `[propext, Quot.sound]` |
| 14 | `cf10_2_cut_free` | `[propext, Quot.sound]` |
| 15 | `cut_free_append_cut` | `[propext, Quot.sound]` |
| 16 | `cut_free_append_not_uncuttable` | `[propext, Quot.sound]` |
| 17 | `cut_free_not_preserved_by_appBlock` | `[propext, Quot.sound]` |
| 18 | `matched_append_not_uncuttable` | `[propext, Quot.sound]` |
| 19 | `not_width_universal_uncuttable` | `[]` |
| 20 | `a294_allEightCutFree10_inhabited` | `[propext]` |
| 21 | `a294_allEightN8_inhabited` | `[propext]` |
| 22 | `checkBlock_union` | `[propext, Quot.sound]` |

Non-theorem obligations (definitions, counted separately, not printed):
`concatAll : List Block → Block` and `NoCutBelow : Nat → Block → Prop`.

## 3. What was done

The recurring gap (rounds 24/25/26, three times): *no lemma composes adjacent
certified blocks into a statement about the concatenated block*, so "every
n = 10 block is uncuttable" is not derivable from the per-block, family-relative
certificates of A292/A293/S86.

### (a) Append lemmas that DO hold (proved)

- **List level** — `concatAll : List Block → Block` with the append law
  `concatAll (l₁ ++ l₂) = appBlock (concatAll l₁) (concatAll l₂)`.
- **`MatchAt` composes** — `matchAt_appBlock : MatchAt m₁ b₁ → MatchAt m₂ b₂ →
  MatchAt (m₁+m₂) (b₁ ++ b₂)`.
- **`SpinCompatible` composes** — `spinCompatible_appBlock`, same shape.
- **`CutAtM` composes at the seam** — `cutAtM_seam : MatchAt m₁ b₁ → MatchAt m₂
  b₂ → CutAtM (m₁+m₂) m₁ (b₁ ++ b₂)`.  This is the positive composition law for
  the exact cut predicate A292/A293 use: per-block `MatchAt` certificates compose
  into a `CutAtM` certificate on the concatenation, width-universally over all
  decompositions (not over one family record).
- **S86 range blocks compose** — `checkBlock_union : checkBlock P lo mid = true →
  checkBlock P mid hi = true → checkBlock P lo hi = true` (for `lo ≤ mid ≤ hi`).
  This is the precise "append/union" lemma S86's blockwise certificate was
  recorded as lacking.

### (a) The append lemma that does NOT hold (the finding, witnessed)

The "uncuttable" predicate is **not** closed under `++`.  `NoCutBelow M B` (the
general form of A293's `n10CutVerdict`, `NoCutBelow 5`) fails to be preserved:
`cut_free_not_preserved_by_appBlock` exhibits two certified cut-free `n = 10`
survivors (`cf10_1`, `cf10_2`, each `A232.CutFree`) whose concatenation
`appBlock cf10_1 cf10_2` **is** cut at the seam: `CutAtM 10 5`.  The structural
reason is `matched_append_not_uncuttable`: any two matched blocks always
concatenate to a block cut at their seam, so uncuttability can never compose.

### (b) What the composed lemma buys — and does not buy

- **Buys** (width-universal, over decompositions): `∀ m₁ m₂ b₁ b₂, MatchAt m₁
  b₁ → MatchAt m₂ b₂ → CutAtM (m₁+m₂) m₁ (appBlock b₁ b₂)` — every concatenation
  of matched blocks is cut at the seam; and `∀ lo mid hi, lo ≤ mid → mid ≤ hi →
  checkBlock P lo mid → checkBlock P mid hi → checkBlock P lo hi` for S86.
- **Does NOT buy** an uncuttability-universal statement.  The width-universal
  "every n = 10 block is uncuttable" (`∀ B : Block, NoCutBelow 5 B`) is **false**,
  not merely unproved: `not_width_universal_uncuttable` refutes it with A293's own
  other-side witness `n10CutOneWitness` (a half-width-5 block cut at `k = 1`).
  A293's verdict is family-relative (`∀ B ∈ allEightCutFree10, …`; 8 of the 48
  `n = 10` survivors), and that is the best that can be stated at that width.

### (c) Inhabited instances (non-vacuity)

- `a294_allEightCutFree10_inhabited` — `cf10_1 ∈ allEightCutFree10`.
- `a294_allEightN8_inhabited` — `n8_1 ∈ allEightN8`.
- `cut_free_not_preserved_by_appBlock` is itself a non-vacuous `∃` (concrete
  `B = cf10_1`, `C = cf10_2` with `CutFree B`, `CutFree C`, and `CutAtM 10 5`).

## 4. Unconditional vs conditional split

- **Unconditional, width-universal (no family membership, no assumption beyond
  the predicate hypotheses):** `matchAt_appBlock`, `spinCompatible_appBlock`,
  `cutAtM_seam`, `matched_append_not_uncuttable`,
  `noCutBelow_five_iff_n10CutVerdict`, `cutFree_implies_noCutBelow_five`,
  `not_width_universal_uncuttable`, `checkBlock_union`, `concatAll_*`,
  `appBlock_assoc`, `halfWidth_of_matchAt`.
- **Concrete / closed data facts (unconditional, about named blocks):**
  `cf10_1_matched`, `cf10_2_matched`, `cf10_1_cut_free`, `cf10_2_cut_free`,
  `cut_free_append_cut`, `cut_free_append_not_uncuttable`,
  `cut_free_not_preserved_by_appBlock`, `a294_allEightCutFree10_inhabited`,
  `a294_allEightN8_inhabited`.

No headline in this file is family-relative; the family-relative verdicts remain
those already certified in A292/A293 and are imported, not re-claimed as
width-universal.

## 5. Non-vacuity witnesses

| claim | witness |
| :--- | :--- |
| `allEightCutFree10` inhabited | `cf10_1` (`a294_allEightCutFree10_inhabited`) |
| `allEightN8` inhabited | `n8_1` (`a294_allEightN8_inhabited`) |
| cut-freeness not preserved | `B = cf10_1`, `C = cf10_2` (`cut_free_not_preserved_by_appBlock`) |
| "every n = 10 block uncuttable" false | `A293.n10CutOneWitness`, cut at `k = 1` (`not_width_universal_uncuttable`) |
| `matched_append_not_uncuttable` non-vacuous | instantiates at `m₁ = m₂ = 5` via `cf10_1`/`cf10_2` |

## 6. Quotable sentence

> Any two matched blocks concatenate to a block that is cut at the seam, so
> cut-freeness (uncuttability) is **not** preserved by block concatenation:
> the width-universal "every n = 10 block is uncuttable" is false (A293's own
> other-side witnesses refute it), and the missing append lemma closes — as a
> decomposition-universal seam-cut law and an S86 range-union law — but not as an
> uncuttability-universal law.

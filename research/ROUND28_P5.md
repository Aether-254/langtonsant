LANE=P5 FILE=A295CutFreenessWidthStructure.lean

# ROUND28 P5 — A295CutFreenessWidthStructure (Front A width structure)

## Deliverable status

| item | value |
| :--- | :--- |
| file | `scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean` |
| lines | 339 |
| wall (single `-M1536` compile) | ~6.6 s |
| `#print axioms` rows | 27 prints (27 theorems); the 1 `def : Prop` obligation (`CutFreeBelow`) is counted separately, not `#print`-ed as a theorem |
| axiom rows | 17 report `[propext, Quot.sound]`, 10 report `does not depend on any axioms` (17 + 10 = 27) |
| md5 (final run) | `021b511a6a990051ff0bd933812ce92f` |
| hard gate | `EXIT=0`, 0 error lines, 0 `sorryAx`, 0 custom `axiom`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `unsafe`, 0 `Classical.choice`, no `lake build`, no `SingleBlackEarly/Full` |
| inhabited witnesses | ≥ 1: `exists_cutFreeBelow_five`, `exists_noCutBelow_six`, `exists_cutAtM_five_one` (concrete blocks) |

## Which width direction is TRUE (measured, not assumed)

The commission's literal monotonicity form splits into two cases, and they
disagree. This lane measured both before proving either.

1. **Prefix predicate (`CutFreeBelow`) — the monotone direction is TRUE and is
   `CutFreeBelow N B → CutFreeBelow M B` for `M ≤ N`.** Proved by `omega`
   (`cutFreeBelow_mono`). The strict counterpart (reverse implication) fails at
   the smallest width: `cf10_1` is `CutFreeBelow 5` but NOT `CutFreeBelow 6`
   (its full width-5 prefix *is* matched) — `not_cutFreeBelow_six_cf10_1`,
   packaged as `cutFreeBelow_reverse_mono_fails`.

2. **Cut predicate (`NoCutBelow`) — the literal monotonicity is FALSE.**
   `NoCutBelow N B → NoCutBelow M B` (`M ≤ N`) is refuted at `N = 6, M = 5` by
   `n10CutOneWitness` (half-width 5): `NoCutBelow 6` is TRUE (vacuously — a
   width-6 cut of a width-5 block is impossible) while `NoCutBelow 5` is FALSE
   (`CutAtM 5 1`). The structural reason is `noCutBelow_of_ne_halfWidth`: a
   block is only ever "interesting" at its own half-width `H`; for every `M ≠ H`
   the `NoCutBelow M` predicate is vacuously true. So `NoCutBelow`'s width
   parameter is NOT a monotone threshold.

So the correct, quotable width structure is:

- **Monotone law (prefix form)**: `cutFreeBelow_mono`.
- **Ceiling law (one direction, every width)**: `cutFreeBelow_implies_noCutBelow`
  — `CutFreeBelow M B → NoCutBelow M B`, generalising A294's width-5 version.
- **Strictness**: `NoCutBelow` is strictly weaker than `CutFreeBelow`
  (`noCutBelow_not_implies_cutFreeBelow`: `NoCutBelow 6 witness` true but
  `CutFreeBelow 6 witness` false — a matched prefix need not complete to a cut).

## The ceiling `CutFree_n ↔ NoCutBelow (n+1)` — FALSE

The candidate equivalence is refuted (`cutFreeBelow_iff_noCutBelow_succ_fails`)
at `n = 5`, `B = n10CutOneWitness`: `CutFreeBelow 5` false (width-1 prefix
`B2` is matched) but `NoCutBelow 6` true. No width hypothesis makes it true; the
only unconditional ceiling is the one-way `CutFreeBelow M → NoCutBelow M`.

## Census ceiling (kernel statement)

Over the materialised list `A232.allEightCutFree10` (the 8 `"cuts": []` records
of the 48-record `a224_n10_survivors.jsonl` scan), all by kernel `decide`:

- `allEightCutFree10_length_census : length = 8`
- `allEightCutFree10_nodup_census : Nodup`
- `allEightCutFree10_cutfree_count : countP n10CutVerdictDec = 8`
- `allEightCutFree10_census_master` (the three together)

**Explicit disclaimer**: this is a count over a *given list*, not a
classification of all words. The "8 of 48" is a data statement — the other 40
records are not materialised in Lean (verified externally: `a224_n10_survivors.jsonl`
has 48 records, 8 with `cuts == []`), so no kernel theorem claims "exactly 8 of
all half-width-5 words".

## What is NOT claimed

- **No width-universality of uncuttability** — A294 already refuted
  `∀ B, NoCutBelow 5 B` (`not_width_universal_uncuttable`); nothing here reopens it.
- **No `C^L` counting bound** over all length-`L` words. The current vocabulary
  has only the materialised survivor lists, no finite type of "all words of
  length `L`", so a genuine `|{B : CutFree n B, len B = L}| ≤ C^L` (with
  `C < 2`) is not available; item 4 was therefore left unclaimed rather than
  faked.
- **No reverse ceiling** `NoCutBelow M → CutFreeBelow M` (refuted, see above).

## Trust boundary

Every statement concerns the closed-block combinatorial system (`Width`,
`MatchAt`, `SpinCompatible`, `CutAtM`, `CutFree`, `NoCutBelow`). No trajectory
assertion about the ant. `def : Prop` count = 1 (`CutFreeBelow`), an obligation,
not a theorem; it is not `#print`-ed as a theorem.

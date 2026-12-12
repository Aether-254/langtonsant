# Round-39 gate logs — LEAD provenance

Both logs below are the **Lead's own** compile in this session (`19:50–20:14 +08:00`),
written by `lean -M1536 -DwarningAsError=true -o <Module>.olean <Module>.lean` run
from each module's own directory with the campaign's explicit `LEAN_PATH`
(the same seven-entry path as `scripts/gate_one.sh`). They are **not** lane-produced
logs and are therefore labelled `LEAD`, not `AMBIGUOUS` — the round-38 D1 defect.

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-c/Round149RankOneCorridorTenRepair` | `gate_Round149.log` | 0 | 1350 s | 158/158 | 1 | 15 | `6bfa83d24ef6306c85ebbc17499e55d0` |
| `persist-d/CaseI105Family18Q8ClauseTable` | `gate_CaseI105.log` | 0 | 6 s | 120/120 | 7 | 0 | `faee13b03ef92b1e6743f818809f30dd` |

Zero `error`, zero `warning`, zero memory-cap messages, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `private theorem`, zero custom `axiom`, zero
`def : Prop` rows printed, in both. Source md5 recomputed *after* the compile and
identical to before, in both.

## Added 20:2x — round-39 P6

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-d/CaseI107Family21Prefix` | `gate_CaseI107.log` | 0 | 11 s | 39/39 | 6 | 18 | `c4a8f79226a23e2221afa26a00bd6b17` |

Same `LEAD` provenance: compiled by the Lead, from the module's own directory, with the
seven-entry `LEAN_PATH`, `-M1536 -DwarningAsError=true`, 2-slot wrapper. 0 error,
0 warning, 0 memory-cap, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `def : Prop` rows printed;
md5 identical before and after.

## Added 20:3x — round-39 P4

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-b/S116CandidateGeomNecessityBundle` | `gate_S116.log` | 0 | 1 s | 8/8 | 0 (all `[propext]` or `[propext, Quot.sound]`) | 0 | `0e726808e2982e529eab7173f38e72b7` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper. 0 error, 0 warning, 0 memory-cap,
0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `decide` blocks in the source, 0 local
`def candidateGeom|countTrue|maskWord`; md5 identical before and after.

## Added 20:5x — round-39 P5

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-d/CaseI106Family18BandOneInhabitation` | `gate_CaseI106.log` | 0 | 3 s | 125/125 | 4 | **0** | `96bb3516a4aabf5f94f1671bf17a55d7` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper. 0 error, 0 warning, 0 memory-cap,
0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `private theorem`; md5 identical before and after.
One `def … : Prop` in the source (`ci106Band1Holds`, **parameterised** — a predicate, not an
obligation, which under the round-39 three-class rule is `PREDICATE` and does not degrade the
verdict). No nullary obligation, therefore no unprinted-obligation row.

## Added 21:0x — round-39 P3

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-c/Round150CorridorSymbolicReduction` | `gate_Round150.log` | 0 | 1 s | 19/19 | 2 | 10 | `c017d646c1b26e4d7fa24fde910041b2` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper, and it imports `Round149`'s signed
`.olean`. 0 error, 0 warning, 0 memory-cap, 0 `sorryAx`, 0 `Lean.ofReduceBool`,
0 `private theorem`, 0 non-theorem rows printed; md5 identical before and after.
Two bare `def : Prop` in the source (`corridor_global_open`, `r150_N11_step_obstruction_open`),
both **nullary and documented OPEN**, and **neither printed** — under the round-39 three-class
rule they are `DECLARED_OBLIGATION` rows, which never degrade a verdict.

## Added 21:1x — round-39 P9

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-d/CaseI108Family20BandOneTable` | `gate_CaseI108.log` | 0 | 4 s | **152/152** | 12 | **0** | `faca83d1a576062bb28e6a5440e98fa5` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper. 0 error, 0 warning, 0 memory-cap,
0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `private theorem`, 0 non-theorem rows printed,
0 unresolved printed names; md5 identical before and after. Source has 2 **parameterised**
predicates (`ci108Band0Holds`, `ci108Band1Holds` → `PREDICATE`) and 3 **nullary documented**
obligations (`ci108_*_obligation` → `DECLARED_OBLIGATION`), none printed.

Note on rulers: the lane's headline "66/66" counts **clauses** (22 band-0 + 44 band-1);
the axiom block has **152** rows. Both are correct — they are different rulers, and the
D5 lesson is to name which one is being quoted.

## Added 21:2x — round-39 P2-retry (the first P2 returned zero bytes; this is the re-dispatch)

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-bprime/BP153VoltageWalkBallot` | `gate_BP153.log` | 0 | 1 s | 14/14 | 3 | **0** | `3f6eb82163c2daa078e4f88ede8ff585` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper. 0 error, 0 warning, 0 memory-cap,
0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `private theorem`, 0 non-theorem rows printed
(the file's one `def`, `bp153_qToP`, is **not** printed); md5 identical before and after.
No `def : Prop` in the source, therefore no obligation row.

## Added 21:3x — round-39 P8 (new width n = 10)

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-a-width/A316CutFreeTenFirstCell` | `gate_A316.log` | 0 | 2 s | 21/21 | 4 | **0** | `28cf49d098cd25c646dc0d57f7924c60` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper. 0 error, 0 warning, 0 memory-cap,
0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `private theorem`, 0 non-theorem rows printed;
md5 identical before and after. One bare `def : Prop`
(`a316_cutFree10_L16_first_cell`, a **predicted** `L = 16` count valued `39340`) — nullary,
documented OPEN/PREDICTION, not printed, therefore a `DECLARED_OBLIGATION` row.

## Added 21:4x — round-39 P7

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-a-width/A315CutFreeTransferRecurrence` | `gate_A315.log` | 0 | 6 s | 42/42 | 9 | **0** | `00f32294cac023cae8b52eecbb086290` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper; imports `A312`'s signed `.olean`.
0 error, 0 warning, 0 memory-cap, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `private theorem`,
0 `def : Prop` in the source at all, 0 non-theorem rows printed; md5 identical before and after.

## Added 21:5x — round-39 P1

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-a-width/A314CutFreeEightThirteen` | `gate_A314.log` | 0 | 2 s | 26/26 | 7 | 12 (inherited) | `36dc2a953dd67deea17a5e137518e57f` |

`LEAD` provenance, same command/`LEAN_PATH`/wrapper; imports `A310`/`A311` signed `.olean`s.
0 error, 0 warning, 0 memory-cap, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `private theorem`.
Two `def : Prop` in the source (`a314_wordProfileCountObligation`, `a314_honesty_boundary`);
**neither is printed** — the printed row is the *theorem* `a314_honesty_boundary_holds`, which
proves the six-fact conjunction. md5 identical before and after.

## Added 21:5x — `A317` (dispatched by ANOTHER thread, gated here)

| module | log | EXIT | wall (Lead) | printed rows | axiom-free theorems | `Classical.choice` rows | md5 (source) |
| :--- | :--- | -: | -: | -: | -: | -: | :--- |
| `persist-a-width/A317CutFreeEightThirteenSymbolic` | `gate_A317.log` | 0 | 1 s | 13/13 | 0 | **0** | `af6c36f75e6aee55c2d30c9ece426fed` |

Provenance: this lane was dispatched from thread `e471e7a2…`, **not** the round-39 thread
`abaeac27…`; it is logged here because the bytes were gated by the same Lead on the same day.
Same command/`LEAN_PATH`/wrapper. 0 error, 0 warning, 0 memory-cap, 0 `sorryAx`,
0 `Lean.ofReduceBool`, 0 `private theorem`, **no `def : Prop` at all**; md5 identical before
and after.

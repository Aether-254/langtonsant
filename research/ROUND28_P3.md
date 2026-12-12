LANE=P3 FILE=S98BotOccupiedWordCharacterization.lean

# ROUND 28 — Lane P3: word-level characterization of `BotOccupied`

## Deliverable status

- **File**: `scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean` (one new file, not renamed, no other `.lean` edited).
- **Lines**: 353.
- **Wall**: < 1 s (all imported `.olean`s already built; `lean -M1536 -DwarningAsError=true`).
- **Gate**: `EXIT=0`, 0 error lines, 0 warning lines, `md5` stable (`7e96c129945de0cc59ece830eaa2ed62` before/after final run).
- **`.olean`**: produced (`S98BotOccupiedWordCharacterization.olean`).

## Axiom audit (from `#print axioms`, 11 prints)

| count | axiom set |
| :--- | :--- |
| 10 | `[propext, Classical.choice, Quot.sound]` (Round-62 baseline, inherited through the imported chain) |
| 1 | `does not depend on any axioms` (`s98_arithmetic_witnesses`) |

- `sorryAx` in `.log`: **0** (grep of the LOG, not just the source).
- custom `axiom`: 0. `native_decide`: 0. `Lean.ofReduceBool`: 0. `unsafe`: 0. `implemented_by`: 0. `opaque`: 0.
- `def … : Prop` counted as a theorem: **none**. The single `def : Prop` is `BotFluxOccupied`, the right-hand-side predicate of the characterization; it is never asserted as a theorem.
- `decide` chunks: one, on closed numerals only (`s98_arithmetic_witnesses`); no word appears in any `decide`. The witness uses the kernel-certified `S95.s95_seam_std_highway_attainment`, not a word-level `decide`.

## The exact characterization (proved, pure kernel)

Under `ConsistentWord P w`, `0 < m`, `wordDrift P w = diagDrift m`:

    S42.BotOccupied m P w  ↔  upDepartures P w (botLayer P w) = m

This is `botOccupied_iff_upDepartures_eq_m`, and it is presented as a named
predicate in `botOccupied_iff_botFluxOccupied`:

    BotFluxOccupied m P w := upDepartures P w (botLayer P w) = m

The right-hand side is a single counting equality over the word's departure
directions (the "flux" across the cut at the bottom layer); it does **not**
quantify over translation classes and does **not** enumerate
`Drift.classPhases`.  Two further equivalent forms are proved:

- `botOccupied_iff_downDepartures_eq_m`: `BotOccupied ↔ downDepartures P w (botLayer P w + 1) = m`
  (arc/flux-conservation across the seam cut `B ↔ B+1`, via `S92.s92_seam_crossing_balance`).
- `botOccupied_iff_visitCountOnLayer_eq_m`: `BotOccupied ↔ visitCountOnLayer P w (botLayer P w) = m`.

## Strongest consequence proved

- **Unconditional necessary condition** (`botOccupied_imp_upDepartures_eq_m`,
  `botOccupied_imp_downDepartures_eq_m`): any witness carries exactly `m`
  up-departures from `B` and exactly `m` down-departures across `B+1 → B`.
- **New unconditional even-layer split** (`botOccupied_whiteS_add_blackN_eq_m`):

        BotOccupied m P w  →  whiteSouthOnLayer(B+1) + blackNorthOnLayer(B+1) = m

  (no `ResidualGapThree`; uses only `botLayer` odd ⇒ `B+1` even).
- **Residual sharpening** (`botOccupied_whiteS_eq_m_of_residual`): under
  `ResidualGapThree`, the black `N → W` summand vanishes, so
  `whiteSouthOnLayer(B+1) = m`.  This is a **re-derivation** of
  `S92.s92_whiteS_B1_eq_m_of_botOccupied` (and `S95`'s iff) — a third
  independent confirmation of the corridor closure, **not** a new reduction:
  it re-expresses `BotOccupied`, it does not remove it.

## Inhabited witness

- `s98_stdHighway_botOccupied : S42.BotOccupied 2 104 TwoCellDiagonal.stdHighwaySE`
  (the file is not a `∀`-only shell).
- `s98_stdHighway_witness` additionally certifies `upDepartures(-1) = 2`,
  `botLayer 104 stdHighwaySE = -1`, and `BotFluxOccupied 2 104 stdHighwaySE`.

## Honest status / what remains open

1. **The characterization does not decompose `BotOccupied`.**  Its RHS still
   mentions `botLayer P w` (the extremal layer), so evaluating it still needs
   the ant's layer profile.  What it gains is replacing the `∀ r : Int`
   class-nonemptiness quantifier by the single flux equality
   `upDepartures(B) = m`, i.e. the exact object the S92/S95 counting corridor
   already manipulates.
2. **No parity obstruction to `ResidualGapThree` is proved.**  `BotOccupied`
   remains the named open degree of freedom for the span-six seam sub-count.
   The residual consequence above is equivalent to the already-known
   `whiteSouthOnLayer(B+1) = m ↔ BotOccupied`; it is reported as a confirmation,
   not as a new reduction.
3. **Option (B) (independence) was not pursued**: exhibiting two certified
   consistent words with identical arc multisets and opposite `BotOccupied`
   would require a second hand-constructed counterexample word in the kernel;
   the positive characterization (A) was the provable route this round.

# PREPRINT_V11_DELTA_V7 — gate summary (round 34, lane F10)

## Deliverable

| cell | value |
| :--- | :--- |
| path | `research/PREPRINT_V11_DELTA_V7.md` |
| lines | **487** (`wc -l`) |
| bytes | **77,595** (`stat -c%s`) |
| md5 | **`1455279e867a2e7be9b8c90f4cda9e7a`** (`md5sum`) |
| predecessor | `research/PREPRINT_V11_DELTA_V6.md` — 595 ls / 59,660 B / `f5c9e4a524b37a382e823817ecaa7eb4` (re-measured) |
| md5 re-checked after install | **yes** — the digest above is the installed file's, taken after the final edit |
| files created by this lane | exactly two: the deliverable and this summary |
| files edited by this lane | **none** |

**No `.lean` file was created, edited or compiled; no `lake build`; no `SingleBlackEarly`/`SingleBlackFull`; no gate tool and no census script executed.** Verbs used: `wc`, `stat`, `md5sum`, `grep`, `sed`, `ls`, `find`, `date -r`, and hand arithmetic.

## Σ digest as stated in the document (all cells 实测 this wake)

| module | lines | bytes | md5 | thm=prints | `[]` | choice | `def:Prop` all/bare/fake |
| :--- | -: | -: | :--- | -: | -: | -: | :-: |
| `[A304]` | 441 | 20,438 | `a3c91201954d524d31eb50b8bbd9eb1b` | 25 | 2 | 0 | 0/0/0 |
| `[A304b]` | 979 | 42,541 | `a76ac017ae8d960e39bada7e095768aa` | 63 | 5 | 0 | 2/1/0 |
| `[A305]` | 843 | 37,808 | `f95bfbb4179971fd35f984aaded41b60` | 47 | 3 | 0 | 3/2/0 |
| `[S112]` | 249 | 11,192 | `ba1bd81e9a99ddbebafae0c911888f00` | 14 | 6 | 0 | 0/0/0 |
| `[BP148]` | 488 | 21,002 | `0d23e8967383cfc90903120af54f4f17` | 27 | 6 | 0 | 0/0/0 |
| `[R144]` | 497 | 22,424 | `48f32e6019fcdfa0baae9f73dcebfc66` | 31 | 26 | 0 | 2/2/0 |
| `[CI98]` | 355 | 17,312 | `4b604cbc940c4e4423895c7d718eba2b` | 26 | 18 | 0 | 0/0/0 |
| **Σ** | **3,852** | **172,717** | — | **233** | **66** | **0** | **7/5/0** |

Cross-checks that closed: `rows = [] + pext + quot` per row; `66 + 53 + 114 = 233`; `thm = prints` in all seven; lines and bytes closed by concatenation of the seven files.

## COUNT DISAGREEMENTs found: **1** (+3 notes)

1. **#1 — the round-34 Σ line count.** `research/CAMPAIGN_STATE.md`:6832 states `Σ 2,807+ lines`; measured **3,852**. `2,807 = 979+843+488+497` = the four closeout rows that carry a line count; `[A304]`/`[S112]`/`[CI98]` show `—` and are silent in the sum. `3,852 − 2,807 = 1,045 = 441+249+355` exactly. Recorded with the new rule **R2** ("a Σ is only a Σ over a complete row set").
2. **Note A (clean)** — `research/GATE_TOOL_ROUND34.md` md5 `d4086e99d110acda1861da126ac6b595`, 779 ls / 63,200 B: record and bytes **match** (the round-33 defect did not repeat).
3. **Note B (clean)** — `[GATE34]`'s own banner `lines=2866` vs `wc -l = 2865` is a disclosed off-by-one; no verdict cell uses it.
4. **Note C (disclosed)** — `research/CAMPAIGN_STATE.md` moved under this delta: **6,849 ls / `49e1d8eabd87ca5859ca0407ba14899d`** at first read → **6,919 ls / `f09d16e930520f0c467ed15ac20969bf`** at 13:55 (round-35 block appended). Every round-34 line citation was re-resolved after the append (`:6490`, `:6664`, `:6678`, `:6705`, `:6744`, `:6821`, `:6832`, `:6841`).

## Byte paths verified (every md5/line/byte cell above comes from these)

Modules (`scratch-codex/`):
`persist-a-width/A304CutFreeClosedFormEight.lean`, `persist-a-width/A304bCutFreeTransferMatrix.lean`, `persist-a-width/A305CutFreeEqualityRegion.lean`, `persist-b/S112CandidateGeomResidueZeroCriterion.lean`, `persist-bprime/BP148PortVoltageFiberCardinality.lean`, `persist-c/Round144RankUsedLadderSixSevenEight.lean`, `persist-d/CaseI98Family19ClauseTable.lean`.

Logs (`research/gate-logs-2026-12-10-round34/`):
`A304CutFreeClosedFormEight.lean.log`, `A304bCutFreeTransferMatrix.lean.log`, `A305CutFreeEqualityRegion.lean.log`, `S112CandidateGeomResidueZeroCriterion.lean.log`, `BP148PortVoltageFiberCardinality.lean.log`, `Round144RankUsedLadderSixSevenEight.lean.log`, `CaseI98Family19ClauseTable.lean.log` (+ their seven `.summary` files, cited only as **claims**).

Tools / paper:
`scripts/gate_round34.py` (2,865 / 128,755 / `41d6c1c2a5bcdde42900c78baaaf621a`), `research/GATE_TOOL_ROUND34.md` (779 / 63,200 / `d4086e99d110acda1861da126ac6b595`), `scripts/fam_census_round34.py` (1,660 / 73,960 / `c4a84b3bd6d3aee5d74d23fedcc582b0`), `research/F9_ROUND34.md` (430 / 22,245 / `6afafb4e051736cb5e0bb2d46ac473d9`), `scripts/gate_round33.py` (2,188 / 96,655 / `358a335f98ff7d444a2e5c376d72537b` — byte-identical, unchanged), `research/GATE_TOOL_ROUND33.md` (1,123 / 82,497 / `eed18b333ab9af2bb9d19a9f1ce1b3b3`), `research/PREPRINT_V11_DELTA_V6.md` (595 / 59,660 / `f5c9e4a524b37a382e823817ecaa7eb4`).

Cross-round evidence used for ERRATA / note C:
`scratch-codex/persist-a-width/A302CutFreeDoublingBreak.lean` (533 / `3aaeeba697da365e5d3b49e5d700a9ff`; `def:Prop` **2 arity-aware / 1 bare**, `:309` parameterised vs `:488` bare), `scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean` (271; obligation at `:247`), `scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean` (`s106_open` at `:199`; no residue-0 `def : Prop` in S106/S108), `scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean` (446 / `b1d76523172a`; the residue-2 theorem at `:278`), `scratch-codex/persist-bprime/BP146…lean` (**248** / 10,880 / `486837fd396e47dea5336e3a47171869`) vs `…/BP145…lean` (**287** / `11eebb38a0b119d2660ed49c192f2ddc`) — the `287→248` class behind `--ledger-remeasure`, round-33 archive (`research/gate-logs-2026-12-10-round33/`, seven logs, re-verified: **2,901** lines / **185** rows / **41** zero-axiom / 0 choice — `[D6]`'s Σ confirmed), round-34 archive `README.md` (`951202009d66197f1081faa1c5cb38ad`), round-35 archive `README.md` (`bc1e71dfc25800e729ab5518df2900e5`) + `LEAD_INDEPENDENT_CHECK.md` (Lead's `[E]` probes, 转述 only), `research/daytona-2026-12-08/SUMMARY.md` mtime class.

Snapshot-time state of round 35 (named in §7 U6, **counted nowhere**): `S113LayerTableMinimalPeriodSelfContained.lean` 195 / 9,570 / `25adef0a1839b1ddda944f88861c56f9`; `Round145RankUsedStrictIncrease.lean` 401 / 18,971 / `5b4235c8e203e5e7466a7b0dc3fe6709` (no log yet); `A306`, `A307`, `CaseI99`, `BP149`, `CaseI100` **absent**.

## Publication verdict

**不得发布 (do not publish).** The honest headline for round 34 requires `A306` — `¬ a296_cutFreeCountingObligation` — and `A306` **does not exist on disk** at this snapshot. The refutation is a **Lead derivation** (`L = max 8 (2b)`, Nat-only, numerically checked `[E]` for `b ≤ 199`), not a kernel theorem, so `a296_cutFreeCountingObligation`'s file-level status stays **OPEN** while its mathematical status is decided. Round 34's `A304 + A305 + A304b` trio is a coherent, fully kernel-checked unit **on its own** (closed form for every `L ≥ 4` at `n = 5`, both density regimes, the 8-bit prefix mechanism) and could be released *without* the `C < 2` sentence — but not with it, and not as the "solved **and** refuted" claim the round's own closeout proposes. Secondary blockers kept in §7: families 16/17/18/19 unproved (family 20 non-existent), `FAM19_TMIN = 5` an extrapolation, `r139_unicyclic_revisit_le_one_open` bare, the `2^24` enumeration exponential, window minimality `[E]` pending `A307`.

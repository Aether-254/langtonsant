# Heartbeat round index — `scratch-codex/persist-*` modules touched on 2026-12-09

**Snapshot taken**: 2026-12-09 16:59:49 +0800 · **cut-off for UNGATED**: mtime < 16:14 (45 min before the snapshot).
**Scope**: `scratch-codex/persist-{a-width,b,bprime,c,d}/*.lean` whose mtime falls on **2026-12-09** (local).
**Mode**: read-only (`stat`, `wc -l`). Nothing built, nothing edited, no `.lean`/`.olean` written.

> **Liveness caveat.** These five trees were being written to *during* this scan. Evidence from three passes three minutes apart: the module count went `306 → 307`, `persist-d/_lean_step_test.lean` changed from 552 to 551 lines, and `persist-d` kept emitting new `CaseI*` files (16:40, 16:50, 16:52, 16:54, 16:59). Every count below is therefore a **snapshot at 16:59:49**, not a stable total. Re-scan before quoting any number as final; the *shape* of the result (which hours are gated, which are not) is stable, the absolute counts are not.

## Method and definitions

| Term | Definition used here |
| :--- | :--- |
| Round | Hour bucket of the module's `.lean` mtime (UTC+8). No round manifest exists in these five trees, and the hour boundary matches the observed burst structure. |
| Lines | `wc -l` (newline count) of the `.lean` source. |
| `olean` | Same-directory, same-basename `.olean`. These trees keep artifacts **beside** the sources (there is no `.lake/build` under any `persist-*`), so this is the only candidate artifact. |
| FRESH | `.olean` exists and `mtime(olean) > mtime(lean)`. |
| STALE | `.olean` exists but is **not newer** than the source — source edited after its last compile. |
| NO_OLEAN | No matching `.olean` in the module's directory. |
| UNGATED | `NO_OLEAN` **and** source mtime older than **45 min** at snapshot (`< 16:14`). A younger no-olean file is *in flight*, not UNGATED. |

**Totals: 307 modules · 213,214 lines · FRESH 219 · STALE 1 · NO_OLEAN 87 · UNGATED 76 · in-flight (no olean, < 45 min) 11.**

---

## 1. Round summary

| Round | Modules | Lines | FRESH | STALE | NO_OLEAN | UNGATED | dirs active |
| :-: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 00:00–00:59 | 24 | 9,005 | 11 | 0 | 13 | 13 | a-width 4, b 2, bprime 5, c 6, d 7 |
| 01:00–01:59 | 20 | 9,346 | 11 | 0 | 9 | 9 | a-width 4, b 1, bprime 2, c 7, d 6 |
| 02:00–02:59 | 11 | 6,826 | 2 | 0 | 9 | 9 | a-width 4, c 3, d 4 |
| 03:00–03:59 | 5 | 3,068 | 4 | 0 | 1 | 1 | a-width 2, bprime 1, c 1, d 1 |
| 04:00–04:59 | 17 | 9,681 | 12 | 0 | 5 | 5 | a-width 3, b 2, bprime 3, c 3, d 6 |
| 05:00–05:59 | 35 | 20,114 | 28 | 0 | 7 | 7 | a-width 5, b 2, bprime 5, c 10, d 13 |
| 06:00–06:59 | 29 | 17,156 | 23 | 0 | 6 | 6 | a-width 9, b 2, bprime 6, c 5, d 7 |
| 07:00–07:59 | 17 | 13,744 | 16 | 0 | 1 | 1 | a-width 3, b 2, bprime 7, c 3, d 2 |
| 08:00–08:59 | 19 | 8,605 | 14 | 0 | 5 | 5 | a-width 3, b 1, bprime 8, c 4, d 3 |
| 09:00–09:59 | 12 | 8,361 | 12 | 0 | 0 | 0 | b 1, bprime 8, d 3 |
| 10:00–10:59 | 14 | 9,157 | 14 | 0 | 0 | 0 | a-width 4, b 1, bprime 3, c 4, d 2 |
| 11:00–11:59 | 15 | 15,558 | 13 | 0 | 2 | 2 | a-width 1, b 1, bprime 8, c 2, d 3 |
| 12:00–12:59 | 15 | 12,293 | 15 | 0 | 0 | 0 | a-width 5, b 1, bprime 6, c 1, d 2 |
| 13:00–13:59 | 16 | 17,633 | 16 | 0 | 0 | 0 | a-width 6, b 2, bprime 5, c 1, d 2 |
| 14:00–14:59 | 15 | 13,351 | 15 | 0 | 0 | 0 | a-width 5, b 1, bprime 4, c 2, d 3 |
| 15:00–15:59 | 18 | 10,887 | 4 | 0 | 14 | 14 | a-width 1, bprime 2, c 1, d 14 |
| 16:00–16:59 | 25 | 28,429 | 9 | 1 | 15 | 4 | a-width 1, b 2, bprime 2, c 2, d 18 |
| **all** | **307** | **213,214** | **219** | **1** | **87** | **76** | 5 dirs |

Per-directory totals:

| dir | modules | lines | FRESH | STALE | NO_OLEAN | UNGATED |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `persist-a-width` | 60 | 37,756 | 49 | 0 | 11 | 11 |
| `persist-b` | 21 | 8,181 | 16 | 0 | 5 | 5 |
| `persist-bprime` | 75 | 48,231 | 63 | 0 | 12 | 12 |
| `persist-c` | 55 | 29,270 | 44 | 1 | 10 | 10 |
| `persist-d` | 96 | 89,776 | 47 | 0 | 49 | 38 |

---

## 2. Modules per round

### Round 00:00–00:59 — 24 modules, 9,005 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| c | `Round78RankGeneralGate` | 210 | 00:01:44 | +546 s | FRESH |
| bprime | `BP70TurnTransitionCensus` | 375 | 00:01:50 | — | **UNGATED** |
| d | `Structural47AllObliqueMaster` | 330 | 00:05:34 | — | **UNGATED** |
| d | `Structural44Beyond2a` | 514 | 00:09:48 | +599 s | FRESH |
| c | `Round79RankEscapeTheorem` | 261 | 00:12:28 | +487 s | FRESH |
| d | `CaseI46Excess` | 692 | 00:14:02 | — | **UNGATED** |
| a-width | `A227SignObstruction` | 505 | 00:15:31 | +352 s | FRESH |
| d | `Structural48Beyond2aGeneral` | 336 | 00:17:56 | +4964 s | FRESH |
| c | `Round80RankDivergenceBridge` | 377 | 00:21:04 | +331 s | FRESH |
| a-width | `A228SignChargeGroup` | 270 | 00:24:52 | +383 s | FRESH |
| b | `S54DiagonalParitySynthesis` | 310 | 00:26:08 | — | **UNGATED** |
| bprime | `BP71ParityAndTurnBounds` | 434 | 00:26:55 | — | **UNGATED** |
| a-width | `A224Obstruction` | 361 | 00:27:52 | — | **UNGATED** |
| a-width | `A229WidthParityMaster` | 214 | 00:30:03 | — | **UNGATED** |
| d | `CaseI49LinearExcess` | 743 | 00:31:26 | — | **UNGATED** |
| bprime | `BP72GrowthDivisibility` | 191 | 00:34:04 | — | **UNGATED** |
| c | `Round76Rank3Excursion` | 190 | 00:39:25 | +703 s | FRESH |
| c | `Round81RevisitMultiplicity` | 298 | 00:40:36 | +179 s | FRESH |
| bprime | `BP73LinearSlopeFourM` | 259 | 00:43:22 | — | **UNGATED** |
| d | `Structural51ObliquePeriodFourA` | 377 | 00:45:21 | — | **UNGATED** |
| b | `S55CellParityBounds` | 645 | 00:47:01 | — | **UNGATED** |
| c | `Round82TreeMultAndFreeGap` | 377 | 00:52:58 | +877 s | FRESH |
| bprime | `BP74StrictWindingGap` | 452 | 00:54:47 | +984 s | FRESH |
| d | `Structural52OrthogonalBounds` | 284 | 00:56:48 | — | **UNGATED** |

### Round 01:00–01:59 — 20 modules, 9,346 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| c | `Round83FrontCMaster` | 371 | 01:05:38 | — | **UNGATED** |
| c | `Round84ArcMultiplicityBound` | 277 | 01:14:09 | +584 s | FRESH |
| d | `Structural50UpperHalfSharpening` | 677 | 01:23:33 | +1040 s | FRESH |
| d | `Structural54GeneralHighwayMaster` | 298 | 01:26:13 | — | **UNGATED** |
| c | `Round86RevisitRankBridge` | 360 | 01:26:36 | +664 s | FRESH |
| c | `Round85OppositeArcParity` | 210 | 01:29:24 | — | **UNGATED** |
| bprime | `BP75PotentialVariationLaw` | 429 | 01:33:28 | +698 s | FRESH |
| a-width | `A231CutFreeSurvivorWitness` | 389 | 01:34:15 | — | **UNGATED** |
| c | `Round87UndirectedFourMult` | 269 | 01:34:53 | +173 s | FRESH |
| b | `S56DiagonalMasterV2` | 277 | 01:35:13 | — | **UNGATED** |
| d | `CaseI53FullLinearExcess` | 1222 | 01:39:19 | — | **UNGATED** |
| c | `Round88MasterEnvelope` | 383 | 01:39:50 | +695 s | FRESH |
| a-width | `A230SpinBlockMonoidLaws` | 715 | 01:41:06 | +833 s | FRESH |
| d | `Structural55UpperHalfLinear` | 234 | 01:41:37 | +2528 s | FRESH |
| a-width | `A232AllEightCutFreeWitnesses` | 913 | 01:44:31 | +633 s | FRESH |
| d | `Structural57ObliqueTurnBounds` | 351 | 01:46:43 | — | **UNGATED** |
| c | `Round89BlankProfileTable` | 760 | 01:48:18 | — | **UNGATED** |
| bprime | `BP76NearExtremalCensus` | 374 | 01:48:45 | +8003 s | FRESH |
| a-width | `A234AllEightN8Survivors` | 619 | 01:50:16 | +355 s | FRESH |
| d | `_header56` | 218 | 01:56:53 | — | **UNGATED** |

### Round 02:00–02:59 — 11 modules, 6,826 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| c | `Round90SingleBlackProfile` | 1394 | 02:01:40 | — | **UNGATED** |
| d | `_tail56` | 323 | 02:02:16 | — | **UNGATED** |
| a-width | `A233WidthFourClassification` | 342 | 02:03:21 | — | **UNGATED** |
| d | `CaseI56RLastExcess` | 2230 | 02:16:06 | — | **UNGATED** |
| d | `Structural59ObliquePotentialLaw` | 365 | 02:25:55 | — | **UNGATED** |
| a-width | `A235SurvivorSymmetryOrbits` | 386 | 02:26:51 | — | **UNGATED** |
| a-width | `A237WidthTwelveFamilies` | 463 | 02:39:14 | — | **UNGATED** |
| c | `Round93RankDeficitBridge` | 259 | 02:40:51 | +4259 s | FRESH |
| a-width | `A236WidthEightDisjointness` | 211 | 02:43:11 | — | **UNGATED** |
| d | `Structural60AllSlopesCompleteMaster` | 253 | 02:52:16 | — | **UNGATED** |
| c | `Round91Rank1And2UndirectedGate` | 600 | 02:53:52 | +3471 s | FRESH |

### Round 03:00–03:59 — 5 modules, 3,068 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| bprime | `BP77NearExtremalImpossibility` | 544 | 03:08:15 | +3243 s | FRESH |
| a-width | `A238WidthSixteenLaws` | 257 | 03:12:24 | — | **UNGATED** |
| a-width | `A235WidthEightStructure` | 711 | 03:54:32 | +86 s | FRESH |
| c | `Round94Rank3FiniteWindowGate` | 334 | 03:57:04 | +89 s | FRESH |
| d | `CaseI57RLastLinearExcess` | 1222 | 03:57:30 | +284 s | FRESH |

### Round 04:00–04:59 — 17 modules, 9,681 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| c | `Round92TwoBlackProfile` | 1633 | 04:02:02 | +92 s | FRESH |
| b | `S57SpanSixElimination` | 394 | 04:02:29 | +19 s | FRESH |
| a-width | `A239WidthTenObstructionGeneral` | 296 | 04:03:10 | +5 s | FRESH |
| d | `CaseI58MidResidueExcess` | 957 | 04:10:44 | +19 s | FRESH |
| d | `Structural58UpperHalfGeneralR` | 983 | 04:35:05 | +617 s | FRESH |
| a-width | `A240WidthTowerMaster` | 454 | 04:45:04 | — | **UNGATED** |
| a-width | `A240WidthHierarchyMaster` | 454 | 04:47:50 | +7 s | FRESH |
| c | `Round96RankOneUnicyclic` | 252 | 04:48:05 | — | **UNGATED** |
| c | `Round95Rank4FiniteWindowGate` | 443 | 04:48:10 | +36 s | FRESH |
| bprime | `BP79NearExtremalBounceKill` | 410 | 04:48:17 | +674 s | FRESH |
| d | `Structural61CaseIIMaster` | 264 | 04:48:24 | — | **UNGATED** |
| d | `CaseI59LinearExcessMaster` | 240 | 04:51:18 | +23 s | FRESH |
| bprime | `BP80DiagonalTradeoffTable` | 448 | 04:52:19 | +1095 s | FRESH |
| d | `Structural61ObliqueMinPeriodSharp` | 365 | 04:52:33 | +19 s | FRESH |
| d | `CaseI60FourthFamilyExcess` | 1213 | 04:53:34 | — | **UNGATED** |
| b | `S58SpanSixPush` | 310 | 04:57:09 | — | **UNGATED** |
| bprime | `BP78B_SpanFourColorParity` | 565 | 04:59:54 | +118 s | FRESH |

### Round 05:00–05:59 — 35 modules, 20,114 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| c | `Round97Rank5AndAsymptoticGate` | 367 | 05:01:31 | +37 s | FRESH |
| a-width | `A241WidthFourteenAndTwenty` | 503 | 05:03:05 | +24 s | FRESH |
| d | `CaseI61FifthFamilyExcess` | 1028 | 05:06:24 | +69 s | FRESH |
| d | `Structural62AllObliqueMasterV2` | 335 | 05:06:38 | +12 s | FRESH |
| c | `Round95FrontCMasterV3` | 198 | 05:08:28 | — | **UNGATED** |
| c | `Round97FourBoardDivergence` | 802 | 05:08:28 | — | **UNGATED** |
| d | `Structural62LowerHalfSharpness` | 379 | 05:08:43 | +68 s | FRESH |
| b | `S58LayerOccupancyBounds` | 529 | 05:10:50 | +82 s | FRESH |
| a-width | `A242WidthEighteenAndTwentyFour` | 440 | 05:14:01 | +117 s | FRESH |
| bprime | `BP81NearExtremalFullKill` | 582 | 05:15:24 | +103 s | FRESH |
| c | `Round98FourBoardProfile` | 1384 | 05:20:10 | +107 s | FRESH |
| c | `Round98RankSixAndHittingLadder` | 436 | 05:21:26 | — | **UNGATED** |
| a-width | `A244WidthTwentyTwoAndTwentyEight` | 441 | 05:21:55 | +83 s | FRESH |
| d | `Structural64LowerHalfMap` | 1182 | 05:22:19 | — | **UNGATED** |
| d | `CaseI63MidResidueLinearExcess` | 1002 | 05:22:53 | — | **UNGATED** |
| a-width | `A243ArbitraryEvenTowerFamilies` | 566 | 05:22:59 | +969 s | FRESH |
| bprime | `BP78FirstVisitColorKill` | 578 | 05:23:18 | +11 s | FRESH |
| d | `Structural63LowerHalfBeyond2a` | 412 | 05:24:20 | — | **UNGATED** |
| c | `Round100FiveBoardDivergence` | 916 | 05:24:29 | +47 s | FRESH |
| bprime | `BP82ShortCorridorKill` | 281 | 05:27:38 | +283 s | FRESH |
| c | `Round99MultiEdgeRevisitHierarchy` | 409 | 05:27:42 | +156 s | FRESH |
| d | `CaseI62FiveFamilyMaster` | 582 | 05:29:21 | +93 s | FRESH |
| c | `Round99FrontCMasterV4` | 283 | 05:31:32 | +81 s | FRESH |
| a-width | `A242WidthTowerMasterV2` | 138 | 05:32:41 | +54 s | FRESH |
| b | `S59DiagonalMasterV3` | 387 | 05:34:22 | +20 s | FRESH |
| d | `Structural64LowerHalfR2Excess` | 496 | 05:34:28 | +1191 s | FRESH |
| d | `Structural66AllSlopesTwelveLeP` | 373 | 05:38:23 | +131 s | FRESH |
| c | `Round101Rank7AndAsymptoticMaster` | 419 | 05:43:19 | +2037 s | FRESH |
| bprime | `BP81CorridorCascade` | 643 | 05:44:19 | +21 s | FRESH |
| d | `Structural63LowerHalfR1Excess` | 709 | 05:45:08 | — | **UNGATED** |
| d | `Structural67OrthogonalSixteenLeP` | 217 | 05:49:36 | +268 s | FRESH |
| d | `CaseI64SixthFamilyExcess` | 1088 | 05:49:45 | +150 s | FRESH |
| bprime | `BP83C0SingletonKill` | 538 | 05:53:40 | +17 s | FRESH |
| d | `Structural68LowerHalfR3Excess` | 542 | 05:55:21 | +23 s | FRESH |
| c | `Round103SixBoardDivergence` | 929 | 05:55:41 | +1353 s | FRESH |

### Round 06:00–06:59 — 29 modules, 17,156 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| a-width | `A246WidthTwentySixAndThirtyTwo` | 555 | 06:00:49 | +2251 s | FRESH |
| c | `Round102Rank8AndWindowHierarchy` | 493 | 06:00:51 | +996 s | FRESH |
| bprime | `BP84UnconditionalTwentyTwoLeP` | 375 | 06:01:40 | +48 s | FRESH |
| d | `Structural69LowerHalfGeneralR` | 599 | 06:01:51 | +29 s | FRESH |
| bprime | `BP83LowerSheetCorridorKill` | 326 | 06:03:28 | — | **UNGATED** |
| a-width | `A245AllWidthsUnifiedMaster` | 224 | 06:05:17 | +1979 s | FRESH |
| a-width | `A247WidthThirtyAndThirtySix` | 574 | 06:05:42 | +1965 s | FRESH |
| b | `S60SpanSixOccupancyAndPeriod` | 317 | 06:10:55 | +448 s | FRESH |
| c | `Round104Rank9AndHittingLadder` | 515 | 06:13:23 | +271 s | FRESH |
| bprime | `BP83C_SingleExcursionKill` | 858 | 06:15:47 | — | **UNGATED** |
| bprime | `BP86DiagonalPeriodTableV2` | 433 | 06:16:26 | — | **UNGATED** |
| b | `S61DiagonalMasterV4` | 235 | 06:19:36 | — | **UNGATED** |
| bprime | `BP85GapThreeObstruction` | 470 | 06:26:44 | +1157 s | FRESH |
| d | `Structural71AllObliqueMasterV3` | 502 | 06:27:03 | +1045 s | FRESH |
| d | `CaseI65SeventhFamilyExcess` | 1615 | 06:28:51 | +308 s | FRESH |
| a-width | `A248WidthThirtyFourAndForty` | 598 | 06:31:32 | +420 s | FRESH |
| d | `CaseI66SevenFamilyMaster` | 386 | 06:35:36 | +9 s | FRESH |
| a-width | `A249WidthThirtyEightAndFortyFour` | 652 | 06:36:39 | +118 s | FRESH |
| a-width | `A250WidthTowerMasterV3` | 230 | 06:40:00 | +5 s | FRESH |
| a-width | `A251WidthFortyTwoAndFortyEight` | 631 | 06:41:52 | — | **UNGATED** |
| d | `CaseI67EighthFamilyExcess` | 1493 | 06:42:58 | +122 s | FRESH |
| d | `Structural70AllCaseIIMasterV2` | 469 | 06:45:08 | +19 s | FRESH |
| c | `Round105Rank10AndFrontCMasterV5` | 538 | 06:46:25 | +712 s | FRESH |
| a-width | `A252WidthFortySixAndFiftyTwo` | 662 | 06:48:02 | — | **UNGATED** |
| d | `CaseI68EightFamilyMaster` | 451 | 06:50:23 | +10 s | FRESH |
| c | `Round106SevenBoardDivergence` | 1041 | 06:53:55 | +3535 s | FRESH |
| c | `Round106Rank11AndHittingLadder` | 269 | 06:57:49 | +66 s | FRESH |
| bprime | `BP88GapTwoBranchBReduction` | 1006 | 06:58:13 | +122 s | FRESH |
| a-width | `A253WidthFiftyAndFiftySix` | 639 | 06:58:29 | +25 s | FRESH |

### Round 07:00–07:59 — 17 modules, 13,744 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| c | `Round107Rank11AndHittingLadder` | 243 | 07:00:25 | +120 s | FRESH |
| bprime | `BP91GapTwoBranchABestOfN` | 599 | 07:07:04 | +105 s | FRESH |
| bprime | `BP87GapTwoBranchAKill` | 941 | 07:07:44 | +96 s | FRESH |
| a-width | `A254WidthFiftyFourAndSixty` | 805 | 07:09:50 | +7 s | FRESH |
| b | `S62GapTwoLayerGeometry` | 261 | 07:11:49 | +251 s | FRESH |
| bprime | `BP88GapTwoBranchBKill` | 1398 | 07:14:08 | +826 s | FRESH |
| a-width | `A255WidthFiftyEightAndSixtyFour` | 668 | 07:18:44 | +579 s | FRESH |
| bprime | `BP89GapTwoSpanSixMaster` | 853 | 07:27:33 | +1159 s | FRESH |
| c | `Round108Rank12AndHittingLadder` | 250 | 07:31:29 | +2613 s | FRESH |
| a-width | `A256WidthSixtyTwoAndSixtyEight` | 688 | 07:42:59 | +657 s | FRESH |
| bprime | `BP89GapTwoBranchBSpanSixKill` | 919 | 07:44:28 | +472 s | FRESH |
| d | `CaseI69NinthFamilyExcess` | 1888 | 07:45:52 | +5539 s | FRESH |
| d | `Structural65LowerHalfR1Linear` | 1254 | 07:46:16 | +1045 s | FRESH |
| b | `S63DiagonalMasterV5` | 258 | 07:54:45 | +283 s | FRESH |
| bprime | `BP90GapTwoBranchAResidualKill` | 725 | 07:56:06 | +237 s | FRESH |
| c | `Round109EightBoardDivergence` | 1131 | 07:56:13 | +40 s | FRESH |
| bprime | `BP90UniversalLeftNorthPos` | 863 | 07:59:43 | — | **UNGATED** |

### Round 08:00–08:59 — 19 modules, 8,605 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| bprime | `BP81B_NearExtremalGateKill` | 770 | 08:00:51 | +22 s | FRESH |
| d | `Structural72LowerHalfNearB` | 442 | 08:02:00 | — | **UNGATED** |
| d | `CaseI70NineFamilyMaster` | 521 | 08:04:33 | +99 s | FRESH |
| a-width | `A257WidthSixtySixAndSeventyTwo` | 670 | 08:04:33 | +235 s | FRESH |
| bprime | `BP90BranchAResidualWhiteC0Kill` | 426 | 08:05:27 | — | **UNGATED** |
| c | `Round110Rank13AndFrontCMasterV6` | 597 | 08:07:10 | +74 s | FRESH |
| bprime | `BP82LowerSheetCorridorKill` | 394 | 08:09:16 | +855 s | FRESH |
| bprime | `BP91BranchAResidualBlackC0Kill` | 453 | 08:09:43 | +230 s | FRESH |
| bprime | `BP93BranchAWhiteC0Kill` | 875 | 08:11:02 | — | **UNGATED** |
| bprime | `BP95BranchABlackC0PairKill` | 265 | 08:11:04 | +45 s | FRESH |
| c | `Round110Rank13AndHittingLadder` | 212 | 08:11:14 | — | **UNGATED** |
| a-width | `A258WidthSeventyAndSeventySix` | 688 | 08:12:52 | +564 s | FRESH |
| c | `probe_rank12` | 26 | 08:14:07 | — | **UNGATED** |
| b | `S64SpanFourBranchAGeometry` | 185 | 08:24:34 | +8 s | FRESH |
| bprime | `BP96BranchANWSuccKill` | 558 | 08:42:56 | +13 s | FRESH |
| a-width | `A259WidthSeventyFourAndEighty` | 711 | 08:53:52 | +4022 s | FRESH |
| c | `Round111Rank14AndHittingLadder` | 214 | 08:54:03 | +4019 s | FRESH |
| bprime | `BP99BranchAMasterReduction` | 233 | 08:57:37 | +110 s | FRESH |
| d | `Structural73AllObliqueMasterV4` | 365 | 08:58:48 | +3608 s | FRESH |

### Round 09:00–09:59 — 12 modules, 8,361 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| bprime | `BP97BranchABlackSuccCorridorKill` | 376 | 09:04:27 | +3240 s | FRESH |
| d | `Structural74LowerHalfR2Linear` | 695 | 09:07:32 | +3105 s | FRESH |
| bprime | `BP97BranchABlackSuccI2Kill` | 626 | 09:09:28 | +2943 s | FRESH |
| bprime | `BP98BranchAWhiteC0Kill` | 929 | 09:22:28 | +9 s | FRESH |
| d | `Structural72LowerHalfR3Step2` | 515 | 09:23:44 | +2193 s | FRESH |
| d | `CaseI71TenthFamilyExcess` | 2392 | 09:30:20 | +1832 s | FRESH |
| bprime | `BP100BranchAWhiteC0Kill` | 559 | 09:31:10 | +1809 s | FRESH |
| bprime | `BP101ResidualIClosure` | 141 | 09:33:33 | +1503 s | FRESH |
| bprime | `BP92BranchABlackSuccKill` | 1023 | 09:38:18 | +1225 s | FRESH |
| bprime | `BP103GapFourUnconditional` | 319 | 09:56:19 | +311 s | FRESH |
| b | `S65DiagonalMasterV6` | 249 | 09:58:35 | +165 s | FRESH |
| bprime | `BP99BranchAWhiteC0Master` | 537 | 09:59:26 | +788 s | FRESH |

### Round 10:00–10:59 — 14 modules, 9,157 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| a-width | `A260WidthTowerMasterV4` | 1261 | 10:01:53 | +582 s | FRESH |
| bprime | `BP104PortVoltageLowerBound` | 724 | 10:12:33 | +27 s | FRESH |
| d | `Structural75LowerHalfR1General` | 279 | 10:15:52 | +14 s | FRESH |
| d | `CaseI72EleventhFamilyExcess` | 2683 | 10:27:07 | +78 s | FRESH |
| c | `Round112Rank15AndHittingLadder` | 356 | 10:33:52 | +41 s | FRESH |
| a-width | `A261WidthNinetyAndNinetySix` | 726 | 10:38:20 | +5 s | FRESH |
| c | `Round114RankSixteenGate` | 358 | 10:39:35 | +26 s | FRESH |
| a-width | `A262WidthNinetyFourAndOneHundred` | 743 | 10:41:34 | +29 s | FRESH |
| b | `S66GapThreeVoltageMaster` | 173 | 10:42:08 | +6 s | FRESH |
| bprime | `BP106AllSlopesUnconditionalEighteen` | 244 | 10:42:23 | +7 s | FRESH |
| bprime | `BP105PeriodLadderFromGapThree` | 524 | 10:44:23 | +14 s | FRESH |
| a-width | `A263WidthCenturyMasterV5` | 507 | 10:46:27 | +27 s | FRESH |
| c | `Round113RankThreeWindowSharp` | 253 | 10:49:46 | +58 s | FRESH |
| c | `Round115RevisitDeficitSharp` | 326 | 10:50:20 | +26 s | FRESH |

### Round 11:00–11:59 — 15 modules, 15,558 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| bprime | `BP110GapThreeSpanEightKill` | 982 | 11:03:44 | +46 s | FRESH |
| bprime | `BP107UniversalLeftNorthGeOne` | 500 | 11:04:05 | +105 s | FRESH |
| bprime | `BP108AllSlopesSixteenLeP` | 443 | 11:04:32 | +167 s | FRESH |
| b | `S67GapThreeLayerGeometry` | 377 | 11:06:00 | +53 s | FRESH |
| bprime | `BP109GapThreeBranch3BSpanSix` | 1263 | 11:09:27 | +59 s | FRESH |
| c | `Round116RankSeventeenGate` | 360 | 11:11:42 | +40 s | FRESH |
| bprime | `BP111GapThreeBranch3AReduction` | 1015 | 11:33:08 | +13 s | FRESH |
| bprime | `BP113AllSlopesEighteenLeP` | 670 | 11:34:52 | — | **UNGATED** |
| c | `Round117MultiEdgeDeficitObstruction` | 432 | 11:41:06 | +200 s | FRESH |
| d | `_trunc_2661` | 2661 | 11:45:52 | — | **UNGATED** |
| d | `CaseI73TwelfthFamilyExcess` | 3200 | 11:48:31 | +157 s | FRESH |
| bprime | `BP112GapThreeBranch3BSpanFour` | 771 | 11:49:52 | +103 s | FRESH |
| d | `Structural76MidResidueLinearExcess` | 1101 | 11:50:56 | +75 s | FRESH |
| bprime | `BP115GapThreeBranch3AWhiteC0Kill` | 888 | 11:56:24 | +44 s | FRESH |
| a-width | `A264WidthNinetyEightAndOneHundredFour` | 895 | 11:57:22 | +27 s | FRESH |

### Round 12:00–12:59 — 15 modules, 12,293 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| a-width | `A265WidthOneHundredTwoAndOneHundredEight` | 858 | 12:01:51 | +46 s | FRESH |
| a-width | `A266WidthOneHundredSixAndOneHundredTwelve` | 858 | 12:04:54 | +80 s | FRESH |
| b | `S68LayerTableGapThreeBounds` | 372 | 12:05:10 | +40 s | FRESH |
| d | `CaseI74TwelveFamilyMaster` | 854 | 12:07:50 | +18 s | FRESH |
| bprime | `BP116GapThreeBranch3ABlackSuccKill` | 1113 | 12:07:57 | +306 s | FRESH |
| a-width | `A267WidthOneHundredTenAndOneHundredSixteen` | 859 | 12:09:29 | +33 s | FRESH |
| a-width | `A268WidthOneHundredFourteenAndOneHundredTwenty` | 860 | 12:12:17 | +52 s | FRESH |
| a-width | `A269WidthOneHundredTwentyMasterV6` | 514 | 12:16:38 | +46 s | FRESH |
| bprime | `BP116GapThreeBranch3B4Kill` | 890 | 12:21:48 | +16 s | FRESH |
| d | `Structural79AllObliqueMasterV5` | 359 | 12:24:41 | +60 s | FRESH |
| bprime | `BP121GapThreeMasterReduction` | 381 | 12:27:31 | +263 s | FRESH |
| bprime | `BP114GapThreeBranch3BSpanSixKill` | 1544 | 12:27:50 | +81 s | FRESH |
| c | `Round118RankThreeMultiEdgeSharp` | 1028 | 12:44:43 | +75 s | FRESH |
| bprime | `BP118UniversalLayerBalanceAndPhiFlow` | 825 | 12:51:24 | +47 s | FRESH |
| bprime | `BP122GapThreeBranch3B6BlackSuccKill` | 978 | 12:58:53 | +360 s | FRESH |

### Round 13:00–13:59 — 16 modules, 17,633 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| b | `S69LayerTableUniversalBalanceMaster` | 602 | 13:07:14 | +67 s | FRESH |
| bprime | `BP119GapThreeBranch3ABlackSuccCompleteKill` | 1232 | 13:11:25 | +204 s | FRESH |
| d | `Structural77LowerHalfR2FullLinear` | 1661 | 13:14:41 | +137 s | FRESH |
| bprime | `BP120GapThreeBranch3AWhiteC0CompleteKill` | 1101 | 13:22:14 | +171 s | FRESH |
| bprime | `BP124GapThreeUniversalWhiteC0Reduction` | 398 | 13:26:12 | +233 s | FRESH |
| a-width | `A270WidthOneHundredTwentyTwoAndOneHundredTwentyEight` | 872 | 13:27:04 | +296 s | FRESH |
| d | `Structural78LowerHalfR3FullLinear` | 4605 | 13:32:12 | +178 s | FRESH |
| a-width | `A271WidthOneHundredTwentySixAndOneHundredThirtyTwo` | 860 | 13:33:27 | +57 s | FRESH |
| a-width | `A272WidthOneHundredThirtyAndOneHundredThirtySix` | 861 | 13:33:33 | +651 s | FRESH |
| bprime | `BP123GapThreeBranch3B6CompleteKill` | 424 | 13:35:22 | +84 s | FRESH |
| a-width | `A273WidthOneHundredThirtyFourAndOneHundredForty` | 862 | 13:35:53 | +91 s | FRESH |
| a-width | `A274WidthOneHundredThirtyEightAndOneHundredTwentyFour` | 865 | 13:39:56 | +324 s | FRESH |
| a-width | `A275WidthOneHundredFortyMasterV7` | 621 | 13:49:14 | +1114 s | FRESH |
| c | `Round119RankTwentyAndFrontCMasterV7` | 811 | 13:52:34 | +38 s | FRESH |
| b | `S70LayerTableGapThreeTwoTailMaster` | 718 | 13:52:58 | +34 s | FRESH |
| bprime | `BP125GapThreeBranch3ACaseAAndB2Kill` | 1140 | 13:59:23 | +394 s | FRESH |

### Round 14:00–14:59 — 15 modules, 13,351 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| bprime | `BP127GapThreeSingleBranchMaster` | 562 | 14:12:57 | +350 s | FRESH |
| c | `Round120RankTwentyOneAndDeficitLadder` | 875 | 14:13:51 | +463 s | FRESH |
| a-width | `A276WidthOneHundredFortyTwoAndOneHundredFortyEight` | 862 | 14:19:14 | +112 s | FRESH |
| a-width | `A277WidthOneHundredFortySixAndOneHundredFiftyTwo` | 864 | 14:22:25 | +113 s | FRESH |
| d | `Structural81LowerHalfR3OddFullLinear` | 1611 | 14:22:52 | +327 s | FRESH |
| b | `S71LayerTableSingleBranchMaster` | 468 | 14:23:12 | +148 s | FRESH |
| bprime | `BP126GapThreeBranch3B6TailKill` | 850 | 14:25:11 | +169 s | FRESH |
| a-width | `A278WidthOneHundredFiftyAndOneHundredFiftySix` | 862 | 14:25:20 | +175 s | FRESH |
| d | `Structural80LowerHalfR4FullLinear` | 2564 | 14:25:37 | +748 s | FRESH |
| a-width | `A279WidthOneHundredFiftyFourAndOneHundredSixty` | 865 | 14:27:36 | +235 s | FRESH |
| a-width | `A280WidthOneHundredFiftyEightAndOneHundredFortyFour` | 866 | 14:33:11 | +301 s | FRESH |
| c | `Round121RankTwentyTwoAndThreeEdgeDeficit` | 1044 | 14:37:36 | +226 s | FRESH |
| bprime | `BP102GapThreeUnconditional` | 164 | 14:39:53 | +340 s | FRESH |
| d | `Structural83LowerHalfR6FullLinear` | 292 | 14:43:43 | +233 s | FRESH |
| bprime | `BP129GapThreeSingleBlackVReduction` | 602 | 14:45:46 | +499 s | FRESH |

### Round 15:00–15:59 — 18 modules, 10,887 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| a-width | `A281WidthOneHundredSixtyAndOneHundredSixtyTwo` | 886 | 15:00:24 | +128 s | FRESH |
| bprime | `BP128GapThreeBranch3B6BottomSheetKill` | 685 | 15:02:05 | +93 s | FRESH |
| d | `_triv` | 8 | 15:08:24 | — | **UNGATED** |
| d | `_scaffold_test` | 392 | 15:08:50 | — | **UNGATED** |
| d | `_s1` | 588 | 15:11:17 | — | **UNGATED** |
| d | `_import_only` | 1 | 15:12:51 | — | **UNGATED** |
| d | `_s3` | 1021 | 15:25:03 | — | **UNGATED** |
| c | `Round122RankTwentyThreeAndFourEdgeDeficit` | 956 | 15:29:01 | +1531 s | FRESH |
| d | `_sN` | 1550 | 15:29:19 | — | **UNGATED** |
| d | `_import34q1` | 1 | 15:32:10 | — | **UNGATED** |
| d | `_a` | 217 | 15:35:04 | — | **UNGATED** |
| d | `_b` | 394 | 15:43:00 | — | **UNGATED** |
| d | `_ringtest` | 7 | 15:46:11 | — | **UNGATED** |
| d | `_normtest` | 2 | 15:46:19 | — | **UNGATED** |
| bprime | `BP131PortVoltageLowerBounds` | 1005 | 15:48:45 | — | **UNGATED** |
| d | `_tactics` | 3 | 15:54:05 | — | **UNGATED** |
| d | `_lean_step_test` | 551 | 15:55:47 | — | **UNGATED** |
| d | `Structural82LowerHalfR5FullLinear` | 2620 | 15:58:40 | +1332 s | FRESH |

### Round 16:00–16:59 — 25 modules, 28,429 lines

| dir | module | lines | mtime | olean − lean | status |
| :--- | :--- | ---: | :-: | ---: | :-: |
| d | `_omega100` | 306 | 16:00:49 | — | **UNGATED** |
| d | `_sorry6` | 392 | 16:01:43 | — | **UNGATED** |
| d | `_grind100` | 306 | 16:02:04 | — | **UNGATED** |
| d | `_grind_step` | 346 | 16:06:37 | — | **UNGATED** |
| d | `Structural84LowerHalfR6EvenFullLinear` | 3216 | 16:07:10 | +166 s | FRESH |
| bprime | `BP103M3HighwayWitness` | 128 | 16:14:10 | +7 s | FRESH |
| a-width | `A282WidthOneHundredSixtyFourAndOneHundredSixtySix` | 886 | 16:14:12 | +805 s | FRESH |
| d | `_medomega100` | 406 | 16:20:56 | — | NO_OLEAN |
| d | `_hardomega100` | 406 | 16:20:56 | — | NO_OLEAN |
| d | `_rfltest` | 5 | 16:23:05 | — | NO_OLEAN |
| d | `_simptest` | 11 | 16:24:36 | — | NO_OLEAN |
| b | `S72LayerTableSpanEightGate` | 768 | 16:30:54 | +1408 s | FRESH |
| bprime | `BP130GapThreeBranch3B6BlackVFinalKill` | 832 | 16:32:20 | +1230 s | FRESH |
| d | `Structural85LowerHalfR7FullLinear` | 3119 | 16:34:14 | +841 s | FRESH |
| b | `S73LayerTableSpanParityAndGapFiveReduction` | 346 | 16:36:29 | +220 s | FRESH |
| d | `CaseI79FourteenthFamilyLinearExcess` | 1887 | 16:40:44 | — | NO_OLEAN |
| d | `_test_split1` | 724 | 16:41:02 | — | NO_OLEAN |
| c | `Round124RUsedUpToThreeWindowGate` | 426 | 16:43:22 | +297 s | FRESH |
| d | `Structural84LowerHalfR6EvenB` | 166 | 16:47:45 | +254 s | FRESH |
| d | `CaseI77FifthFamilyLinearExcessV2` | 3926 | 16:50:32 | — | NO_OLEAN |
| d | `CaseI76FifthFamilyLinearExcess` | 5264 | 16:52:36 | — | NO_OLEAN |
| d | `_test_case0` | 416 | 16:53:19 | — | NO_OLEAN |
| d | `CaseI77SixthFamilyLinearExcess` | 3026 | 16:54:45 | — | NO_OLEAN |
| c | `Round123RankTwentyFourAndFiveEdgeDeficit` | 1115 | 16:58:34 | -230 s | STALE |
| d | `_tiny` | 6 | 16:59:26 | — | NO_OLEAN |

---

## 3. UNGATED modules — 76

`.lean` with **no `.olean`** and a source mtime older than 45 minutes at 16:59 (`< 16:14`), ordered by mtime.

| # | dir | module | lines | mtime | age | note |
| -: | :--- | :--- | ---: | :-: | ---: | :--- |
| 1 | bprime | `BP70TurnTransitionCensus` | 375 | 00:01 | 17.0 h | real module name — **ungated** |
| 2 | d | `Structural47AllObliqueMaster` | 330 | 00:05 | 16.9 h | real module name — **ungated** |
| 3 | d | `CaseI46Excess` | 692 | 00:14 | 16.8 h | real module name — **ungated** |
| 4 | b | `S54DiagonalParitySynthesis` | 310 | 00:26 | 16.6 h | real module name — **ungated** |
| 5 | bprime | `BP71ParityAndTurnBounds` | 434 | 00:26 | 16.5 h | real module name — **ungated** |
| 6 | a-width | `A224Obstruction` | 361 | 00:27 | 16.5 h | real module name — **ungated** |
| 7 | a-width | `A229WidthParityMaster` | 214 | 00:30 | 16.5 h | real module name — **ungated** |
| 8 | d | `CaseI49LinearExcess` | 743 | 00:31 | 16.5 h | real module name — **ungated** |
| 9 | bprime | `BP72GrowthDivisibility` | 191 | 00:34 | 16.4 h | real module name — **ungated** |
| 10 | bprime | `BP73LinearSlopeFourM` | 259 | 00:43 | 16.3 h | real module name — **ungated** |
| 11 | d | `Structural51ObliquePeriodFourA` | 377 | 00:45 | 16.2 h | real module name — **ungated** |
| 12 | b | `S55CellParityBounds` | 645 | 00:47 | 16.2 h | real module name — **ungated** |
| 13 | d | `Structural52OrthogonalBounds` | 284 | 00:56 | 16.1 h | real module name — **ungated** |
| 14 | c | `Round83FrontCMaster` | 371 | 01:05 | 15.9 h | real module name — **ungated** |
| 15 | d | `Structural54GeneralHighwayMaster` | 298 | 01:26 | 15.6 h | real module name — **ungated** |
| 16 | c | `Round85OppositeArcParity` | 210 | 01:29 | 15.5 h | real module name — **ungated** |
| 17 | a-width | `A231CutFreeSurvivorWitness` | 389 | 01:34 | 15.4 h | real module name — **ungated** |
| 18 | b | `S56DiagonalMasterV2` | 277 | 01:35 | 15.4 h | real module name — **ungated** |
| 19 | d | `CaseI53FullLinearExcess` | 1222 | 01:39 | 15.3 h | real module name — **ungated** |
| 20 | d | `Structural57ObliqueTurnBounds` | 351 | 01:46 | 15.2 h | real module name — **ungated** |
| 21 | c | `Round89BlankProfileTable` | 760 | 01:48 | 15.2 h | real module name — **ungated** |
| 22 | d | `_header56` | 218 | 01:56 | 15.0 h | scratch fragment (leading `_`) — not a module by design |
| 23 | c | `Round90SingleBlackProfile` | 1394 | 02:01 | 15.0 h | real module name — **ungated** |
| 24 | d | `_tail56` | 323 | 02:02 | 15.0 h | scratch fragment (leading `_`) — not a module by design |
| 25 | a-width | `A233WidthFourClassification` | 342 | 02:03 | 14.9 h | real module name — **ungated** |
| 26 | d | `CaseI56RLastExcess` | 2230 | 02:16 | 14.7 h | real module name — **ungated** |
| 27 | d | `Structural59ObliquePotentialLaw` | 365 | 02:25 | 14.6 h | real module name — **ungated** |
| 28 | a-width | `A235SurvivorSymmetryOrbits` | 386 | 02:26 | 14.5 h | real module name — **ungated** |
| 29 | a-width | `A237WidthTwelveFamilies` | 463 | 02:39 | 14.3 h | real module name — **ungated** |
| 30 | a-width | `A236WidthEightDisjointness` | 211 | 02:43 | 14.3 h | real module name — **ungated** |
| 31 | d | `Structural60AllSlopesCompleteMaster` | 253 | 02:52 | 14.1 h | real module name — **ungated** |
| 32 | a-width | `A238WidthSixteenLaws` | 257 | 03:12 | 13.8 h | real module name — **ungated** |
| 33 | a-width | `A240WidthTowerMaster` | 454 | 04:45 | 12.2 h | real module name — **ungated** |
| 34 | c | `Round96RankOneUnicyclic` | 252 | 04:48 | 12.2 h | real module name — **ungated** |
| 35 | d | `Structural61CaseIIMaster` | 264 | 04:48 | 12.2 h | real module name — **ungated** |
| 36 | d | `CaseI60FourthFamilyExcess` | 1213 | 04:53 | 12.1 h | real module name — **ungated** |
| 37 | b | `S58SpanSixPush` | 310 | 04:57 | 12.0 h | real module name — **ungated** |
| 38 | c | `Round95FrontCMasterV3` | 198 | 05:08 | 11.9 h | real module name — **ungated** |
| 39 | c | `Round97FourBoardDivergence` | 802 | 05:08 | 11.9 h | real module name — **ungated** |
| 40 | c | `Round98RankSixAndHittingLadder` | 436 | 05:21 | 11.6 h | real module name — **ungated** |
| 41 | d | `Structural64LowerHalfMap` | 1182 | 05:22 | 11.6 h | real module name — **ungated** |
| 42 | d | `CaseI63MidResidueLinearExcess` | 1002 | 05:22 | 11.6 h | real module name — **ungated** |
| 43 | d | `Structural63LowerHalfBeyond2a` | 412 | 05:24 | 11.6 h | real module name — **ungated** |
| 44 | d | `Structural63LowerHalfR1Excess` | 709 | 05:45 | 11.2 h | real module name — **ungated** |
| 45 | bprime | `BP83LowerSheetCorridorKill` | 326 | 06:03 | 10.9 h | real module name — **ungated** |
| 46 | bprime | `BP83C_SingleExcursionKill` | 858 | 06:15 | 10.7 h | real module name — **ungated** |
| 47 | bprime | `BP86DiagonalPeriodTableV2` | 433 | 06:16 | 10.7 h | real module name — **ungated** |
| 48 | b | `S61DiagonalMasterV4` | 235 | 06:19 | 10.7 h | real module name — **ungated** |
| 49 | a-width | `A251WidthFortyTwoAndFortyEight` | 631 | 06:41 | 10.3 h | real module name — **ungated** |
| 50 | a-width | `A252WidthFortySixAndFiftyTwo` | 662 | 06:48 | 10.2 h | real module name — **ungated** |
| 51 | bprime | `BP90UniversalLeftNorthPos` | 863 | 07:59 | 9.0 h | real module name — **ungated** |
| 52 | d | `Structural72LowerHalfNearB` | 442 | 08:02 | 9.0 h | real module name — **ungated** |
| 53 | bprime | `BP90BranchAResidualWhiteC0Kill` | 426 | 08:05 | 8.9 h | real module name — **ungated** |
| 54 | bprime | `BP93BranchAWhiteC0Kill` | 875 | 08:11 | 8.8 h | real module name — **ungated** |
| 55 | c | `Round110Rank13AndHittingLadder` | 212 | 08:11 | 8.8 h | real module name — **ungated** |
| 56 | c | `probe_rank12` | 26 | 08:14 | 8.8 h | probe script — throwaway by design |
| 57 | bprime | `BP113AllSlopesEighteenLeP` | 670 | 11:34 | 5.4 h | real module name — **ungated** |
| 58 | d | `_trunc_2661` | 2661 | 11:45 | 5.2 h | scratch fragment (leading `_`) — not a module by design |
| 59 | d | `_triv` | 8 | 15:08 | 1.9 h | scratch fragment (leading `_`) — not a module by design |
| 60 | d | `_scaffold_test` | 392 | 15:08 | 1.8 h | scratch fragment (leading `_`) — not a module by design |
| 61 | d | `_s1` | 588 | 15:11 | 1.8 h | scratch fragment (leading `_`) — not a module by design |
| 62 | d | `_import_only` | 1 | 15:12 | 1.8 h | scratch fragment (leading `_`) — not a module by design |
| 63 | d | `_s3` | 1021 | 15:25 | 1.6 h | scratch fragment (leading `_`) — not a module by design |
| 64 | d | `_sN` | 1550 | 15:29 | 1.5 h | scratch fragment (leading `_`) — not a module by design |
| 65 | d | `_import34q1` | 1 | 15:32 | 1.5 h | scratch fragment (leading `_`) — not a module by design |
| 66 | d | `_a` | 217 | 15:35 | 1.4 h | scratch fragment (leading `_`) — not a module by design |
| 67 | d | `_b` | 394 | 15:43 | 1.3 h | scratch fragment (leading `_`) — not a module by design |
| 68 | d | `_ringtest` | 7 | 15:46 | 1.2 h | scratch fragment (leading `_`) — not a module by design |
| 69 | d | `_normtest` | 2 | 15:46 | 1.2 h | scratch fragment (leading `_`) — not a module by design |
| 70 | bprime | `BP131PortVoltageLowerBounds` | 1005 | 15:48 | 1.2 h | real module name — **ungated** |
| 71 | d | `_tactics` | 3 | 15:54 | 1.1 h | scratch fragment (leading `_`) — not a module by design |
| 72 | d | `_lean_step_test` | 551 | 15:55 | 1.1 h | scratch fragment (leading `_`) — not a module by design |
| 73 | d | `_omega100` | 306 | 16:00 | 1.0 h | scratch fragment (leading `_`) — not a module by design |
| 74 | d | `_sorry6` | 392 | 16:01 | 1.0 h | scratch fragment (leading `_`) — not a module by design |
| 75 | d | `_grind100` | 306 | 16:02 | 1.0 h | scratch fragment (leading `_`) — not a module by design |
| 76 | d | `_grind_step` | 346 | 16:06 | 0.9 h | scratch fragment (leading `_`) — not a module by design |

Split: **55 real-named modules** UNGATED, **21** `_`-prefixed / probe scratch files.

---

## 4. STALE modules — 1

| dir | module | lines | lean mtime | olean older by |
| :--- | :--- | ---: | :-: | ---: |
| c | `Round123RankTwentyFourAndFiveEdgeDeficit` | 1115 | 16:58:34 | 230 s |

Source edited after its last compile, both within minutes of the snapshot — a compile in progress, not a coverage hole. Listed for completeness only.

## 4b. In flight — 11 `NO_OLEAN` modules younger than 45 min

| dir | module | lines | mtime | age |
| :--- | :--- | ---: | :-: | ---: |
| d | `_medomega100` | 406 | 16:20:56 | 39 min |
| d | `_hardomega100` | 406 | 16:20:56 | 39 min |
| d | `_rfltest` | 5 | 16:23:05 | 37 min |
| d | `_simptest` | 11 | 16:24:36 | 35 min |
| d | `CaseI79FourteenthFamilyLinearExcess` | 1887 | 16:40:44 | 19 min |
| d | `_test_split1` | 724 | 16:41:02 | 19 min |
| d | `CaseI77FifthFamilyLinearExcessV2` | 3926 | 16:50:32 | 9 min |
| d | `CaseI76FifthFamilyLinearExcess` | 5264 | 16:52:36 | 7 min |
| d | `_test_case0` | 416 | 16:53:19 | 6 min |
| d | `CaseI77SixthFamilyLinearExcess` | 3026 | 16:54:45 | 5 min |
| d | `_tiny` | 6 | 16:59:26 | 0 min |

Not flagged UNGATED: too young to have been compiled yet. Watch these in the next heartbeat — if any is still olean-less at the next scan it becomes UNGATED.

---

## 5. Observations for the coordinator

1. **The hole is `persist-d`, rounds 15–16.** Round 15: 14 `persist-d` modules, 13 NO_OLEAN, 13 UNGATED. Round 16: 18 modules, 15 NO_OLEAN, 4 UNGATED. Rounds 11–14 in that same tree are all FRESH — so this is a recent, local break, not a chronic one.
2. **Rounds 09, 10, 12, 13, 14 are fully gated** (72 modules, 0 UNGATED, 0 NO_OLEAN) — the clean stretch of the day.
3. **Most UNGATED files are not modules.** 21 of 76 are `_`-prefixed fragments (`_triv` 8 lines, `_import_only` 1, `_tactics` 3, `_normtest` 2, `_ringtest` 7, `_s1`/`_s3`/`_sN`/`_a`/`_b`, `_header56`, `_tail56`, `_trunc_2661`, `_scaffold_test`, `_import34q1`, `_lean_step_test`, `_omega100`, `_sorry6`, `_grind100`, `_grind_step`) plus `probe_rank12` (26 lines). Missing oleans there are expected; they only dilute the coverage signal. Recommend moving them to a `.gitignore`d `_scratch/` subdirectory at the next safe point (a move, not a deletion — this audit changes nothing).
4. **55 real-named modules have no olean at all**, spread over rounds 00–11 and 15. Earliest: `BP70TurnTransitionCensus` (00:01, 375 lines). Latest: `BP131PortVoltageLowerBounds` (15:48, 1,005 lines). Any round report citing one of these is citing an **ungated** artifact — either compile it or stop citing it.
5. **Size asymmetry**: `persist-d` holds 89,776 of 213,214 lines today (42 %) in 96 of 307 modules — its modules average 935 lines versus 695 overall, which is where compile cost and olean lag both concentrate. The gating fix should start there.
6. **Metric caveat**: a FRESH olean proves *elaboration succeeded*, not that the module is axiom-clean. Nothing here inspects `#print axioms`; UNGATED is a coverage flag, never a soundness verdict.


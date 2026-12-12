# Daytona RTX 5090 — external-evidence synthesis (round 39, lane F11)

**TIER: EVIDENCE — external exact computation, not a theorem.**

Everything below is either (a) a byte read out of a file that exists in
`research/daytona-2026-12-08/`, or (b) exact integer/string arithmetic recomputed from those bytes and printed
with the command that reproduces it. **No BFS or SAT statement here is proved, and none is kernel-checked.**
No Lean file was compiled, imported or opened as an `.olean`; `StandardHighway.lean` was read **as text only**, to
compare a 104-character string. No solver, GPU or `.cnf` was run; no `.cnf` exists in this repository.

| field | value |
| :--- | :--- |
| note | `research/DAYTONA_RT5090_SYNTHESIS.md` (this file, owned by lane F11, round 39) |
| written | 2026-12-10 (round 39) |
| snapshot boundary — **newest file in the archive** | `research/daytona-2026-12-08/SUMMARY.md`, mtime `2026-12-09 23:01:51.396 +0800`, **35,440 B, 487 lines**, `sha1 51b2d1a3e6edab1fabfc7b07d31334793c993e84` |
| last **measurement** in the archive | shutdown stamp `2026-12-08T15:45:46Z` (`DAYTONA_SHUTDOWN_DONE.txt`, 21 B) |
| frozen measurement bytes | `sweep_results.log` `sha1 9d4b9cdaabe920b3235365a66fc5232e5e581ca5` (21,300 B) · `sat_results.log` `sha1 a4896f645d78daddf303ba19cb5208dcf08858bc` (3,017 B) — both still identical to the hashes the R21/R22 audits recorded |
| archive size | 42 measurement artefacts (38 in `sat-logs/` + `sweep_results.log`, `sat_results.log`, `last_sync_attempt.txt`, `DAYTONA_SHUTDOWN_DONE.txt`) + 7 prose files (`SUMMARY.md` and 6 cross-check reports) |
| scope | read-only. This lane writes this file and nothing else. `research/daytona-2026-12-08/` is untouched; `research/CAMPAIGN_STATE.md` is quoted, never edited |

**Snapshot warning that must travel with every quote.** The newest artefact (`SUMMARY.md`, 35,440 B) is **1,396 B
newer** than the 34,044 B / `sha1 db12c080…` state that `DAYTONA_CROSSCHECK_ROUND23.md` audited. **No file inside
the archive audits the final state.** §6 below is a partial, text-only audit of it, and §8 reserves the slot for the
next round.

---

## §0 Five rules that make the rest of this note readable

1. **No `mtime` in this archive is a job timestamp.** All 42 measurement mtimes are *archive-copy* times, in two
   batches (`15:23:44.122 … 15:24:51.199Z` = 25 files, `15:44:36.449 … 15:45:46.591Z` = 17 files). Proof internal to
   the archive: `sat_results.log:22` says `P80` finished `12:05:05Z`, but `P80_kissat.out` has mtime `15:23:48.769Z`
   — a 3 h 18 m gap. Only in-log clocks are usable. (Rule established in `DAYTONA_CROSSCHECK_ROUND19.md` §3.3 and
   `…ROUND20.md` PR-2/PR-4; re-derived in §5 below.)
2. **Every SAT verdict is box-relative.** `s UNSATISFIABLE` means "no phase word of period `P`, drift `(-2,-2)`,
   confined to `z ∈ [-10,10]`, `u ∈ [-20,12]`". It is **not** "no highway of period `P`". The box is *complete* for a
   period only when `Z ≥ P/2` and `u ⊇ [-(P/2+2), P/2-2]` — i.e. only for `P ≤ 20`. **All six UNSAT verdicts are at
   `P ≥ 50`, so every one of them is on an incomplete box** (§4.3).
3. **Trust grade.** No LRAT/LPR proof object was retained for any verdict: all six UNSAT rows are `\SAT`-grade
   (trusted encoding + trusted solver), never `\LR`/`\K`. Two of the six (`P = 64`, `P = 74`) rest on a CaDiCaL whose
   version, build and commit are **UNVERIFIED — not in the archive** (16-byte `s UNSATISFIABLE` files).
4. **Enumeration ≠ proof, and counts ≠ rates.** The `816,100,200` pairs, five `states`, five `steps executed` and all
   histogram/drift buckets are *counts*; no timing dispute can move them. The five `Mstep/s` and `wall time` figures
   are *rates measured while the GPU was shared* (a ParaFROST search was resident on the same 5090 for 100 % of the
   1,382 s campaign), so they are one-sided bounds: measured ≤ uncontended. The penalty magnitude is
   **UNVERIFIED — not in archive** (ParaFROST's live search table has no time column).
5. **Cite `research/CAMPAIGN_STATE.md` by sentence, never by line number.** It is an append-only log written by many
   lanes: the Daytona resource sentence moved `:188 → :278 → :539 → :555` during 12-09 alone, and the file is now
   ~4,078+ lines. Line numbers below are given for convenience only and are stale on arrival.

---

## §1 What the machine actually contributed — one row per artefact

Figure column is **verbatim** (commas added only where the source prints none). `[V]` = verified in this note by the
command in §5; `UNVERIFIED` = the archive cannot establish it.

| ID | artefact (path) | what it establishes |
| :-- | :--- | :--- |
| **A1** | `sweep_results.log` (21,300 B, 417 lines) | Host `NVIDIA GeForce RTX 5090 (sm_120, 170 SMs, 31.4 GiB)` `[V]`. Five nested two-black-cell stages `[V]`: `R=32`: `8,923,200` pairs / `99,882,778,835` steps / `9.760 s` / `10,233.81 Mstep/s`; `R=50`: `52,025,100` / `567,451,716,669` / `49.781 s` / `11,398.99`; `R=64`: `138,453,120` / `1,494,957,211,843` / `126.462 s` / `11,821.37`; `R=80`: `335,936,160` / `3,604,649,599,526` / `341.330 s` / `10,560.59`; `R=100`: `816,100,200` / `8,719,929,573,884` / `808.926 s` / `10,779.64`. `Σ wall = 1,336.259 s = 22.271 min` `[V]`. Canonical word printed 5×, one distinct string, `104` chars, `46 L / 58 R` `[V]`. All four non-standard counters `= 0` in all five stages. Top-50 blocks: `sha1 d797f401c38d / e7f7238f49ae / f5630ee83f47 / 4a1c3ac0bab5 / 4a1c3ac0bab5`, `R=80 ≡ R=100` `[V]`. Stage boards are **512, 512, 512, 1024, 1024** (not uniform) `[V]` |
| **A2** | `sat_results.log` (3,017 B, 47 lines) | `21` `START` / `13` `DONE` lines `[V]`; `6` junk launches with empty `$P` (`sweepL_.cnf`, `result=ERROR` after 2 s); `8` jobs with `START` and no `DONE` `[V]`; six UNSAT `elapsed` `281 / 929 / 5,415 / 1,765 / 3,467 / 73,962 s`, `Σ = 85,819 s` `[V]`; `p104_parafrost_gpu` `elapsed=85619s result=s UNKNOWN`; `[SCHED] Scheduler started (target_cpu=14, queued_P=29)` |
| **A3** | `sat-logs/*.out` (29 solver transcripts) | exactly **7** `^s ` lines `[V]`: `6 × s UNSATISFIABLE` (`P50,P62,P70,P80` Kissat; `P64,P74` CaDiCaL 16 B) + `0 × s SATISFIABLE` + `1 × s UNKNOWN` (`p104_parafrost.out:1213`). `P96_parafrost.out` = **51 B**, one line `WARNING - cannot map to cores/SM due to unknown SM` `[V]` — the CNF was never read |
| **A4** | `sat-logs/gen_{50,62,64,70,74,88,92,96,100}.log` (9 files, 48–50 B) | CNF headers, e.g. `gen_100.log`: `vars 1503208 clauses 6042409 xors 0 W-vars 1..100` `[V]`; all nine say `xors 0` (the `--plain` expansion). No `gen_80.log`, no `gen_84.log`, no `gen_104` |
| **A5** | solver banners inside A3 | `P80_kissat.out:18` `parsed 'p cnf 960578 3873279'`; `P84_kissat.out:18` `'p cnf 1059424 4268673'`; `p104_cpu_kissat.out:18` *and* `p104_parafrost.out:23` both give `1626254 / 6533981` `[V]`. Kissat `4.0.4 8af8e56f…`; ParaFROST `v4.1.1`; **CaDiCaL version UNVERIFIED — not in archive** |
| **A6** | `DAYTONA_SHUTDOWN_DONE.txt`, `last_sync_attempt.txt`, tail of A1 | `2026-12-08T15:45:46Z` (21 B, mtime equal to the content second); `2026-12-08T15:44:43Z` (63 s earlier); `=== CAMPAIGN ALL DONE Tue Dec  8 15:43:11 UTC 2026 ===` (155 s earlier) `[V]` |
| **A7** | `DAYTONA_CROSSCHECK_2026-12-09.md` (16,442 B) | "headline claims hold 21/21"; 8 secondary `DIFFER` (`D-1`…`D-8`) + `D-9` recorded as not adjudicable inside the archive |
| **A8** | `DAYTONA_CROSSCHECK_ROUND19.md` (49,088 B) | 80 checks = **50 AGREE / 16 DIFFER / 3 UNREPRODUCIBLE / 11 NEW**. New material: per-stage `steps executed` (all five, sum reproduces the printed cumulative exactly), Kissat conflict totals (`910,435,210`, of which `733,064,149 = 80.52 %` produced no verdict), `P=80/84/104` CNF sizes recoverable from solver headers, the 8-job SIGKILL signature, ParaFROST resident for the whole campaign |
| **A9** | `DAYTONA_CROSSCHECK_ROUND20.md` (46,168 B) | 58 checks = **22 AGREE / 21 DIFFER / 3 UNREPRODUCIBLE / 12 NEW**. New material: full 21-row job ledger; `Σ wall 1,336.259 s` vs stamp span `1,382 s` (excess `45.741 s = 3.31 %`, monotone per stage); shared-GPU direction one-sided, magnitude `NOT IN ARCHIVE`; `P64/P74` = 16 B, `P50/62/70/80_cadical.out` = 10 B `c UNKNOWN`, six `_cadical.out` = 0 B |
| **A10** | `DAYTONA_CROSSCHECK_ROUND21.md` (22,883 B) | 19/19 claimed prose corrections present; **15/15** sampled load-bearing claims AGREE; 3 cosmetic defects introduced by the patch pass (`N-1`…`N-3`) |
| **A11** | `DAYTONA_CROSSCHECK_ROUND22.md` (20,709 B) | **14/14** sampled claims AGREE; `N-1`…`N-3` all fixed; 6 packaging differences (`SUMMARY.md` line count 473 not 474; module-count mismatches in the release artefacts; missing PDF for the current milestone set) — none arithmetic |
| **A12** | `DAYTONA_CROSSCHECK_ROUND23.md` (45,591 B) | the 17-patch audit: **13 APPLIED · 3 APPLIED-BUT-WRONG · 1 NOT APPLIED**, plus `R23-1`…`R23-10`. Its byte baseline (`SUMMARY.md` 34,044 B, `sha1 db12c080…`) is **superseded** by the current 35,440 B file |
| **A13** | `SUMMARY.md` (35,440 B, 487 lines, newest) | the consolidation: claims "All 21 headline numbers AGREE" + 14 in-document discrepancies `D1…D14`; already carries the corrected `22.27 min`, `≤ 70` bound, `48–50` gen-log sizes, `1.626254/6.533981 M` for `P=104`, and the CaDiCaL caveat in both the §1 row and the trust-base bullet |
| **A14** | (negative evidence) | The archive contains **no Lean content**: the only `.lean` token in the 42 artefacts is the `rule` banner `(LangtonsAnt.lean)` `[V]`. No `.cnf` exists anywhere in the repo (`find -name '*.cnf'` → nothing outside `.lake`); no LRAT/LPR; no `dmesg`/`journalctl`/OOM line; no launcher script; no `nproc`/cgroup line |

**UNVERIFIED items inside the machine's own record** (each is "the archive does not contain it", not "the number is
wrong"): host vCPU count and RAM limit (§0-5 / A1 vs `CAMPAIGN_STATE` prose); the per-stage `T_entry` **median
`9977`** and **mean `10xxx`** (§2 M12); CaDiCaL's identity (A3/A5); the cause of the `≈15:24Z` kill cluster and why
`P100` CPU survived it by 20.1 min; the magnitude of the GPU-sharing penalty; `queued_P=29`.

---

## §2 Agreement matrix — Daytona figure vs a Lean module or an F9 census

Two external fronts report figures that *touch* Daytona: the Lean standard-highway certificate in
`StandardHighway.lean` (the same 104-character word) and the rotation table in
`research/BP143_CONSISTENCY_CENSUS_ROUND24.md` (the same word's 104 rotations). The F9 chain
(`research/F9_ROUND29…38.md`) measures family-17/18/19 clause geometry — `grep -c highway research/F9_ROUND*.md` is
**0 in all ten files** — so it supplies no overlapping figure at all.

| # | figure | Daytona side (source) | Lean / F9 side (source) | verdict |
| -: | :--- | :--- | :--- | :--- |
| M1 | the 104-character read word, as a string | `sweep_results.log:11,94,177,260,343` — 5 occurrences, 1 distinct string `[V]` | `StandardHighway.lean:38` `def highwayWord : List Bool := "LLRL…LLRRRR"` (text read) `[V]` | **MATCH** — byte-identical (`set(words) == {lean}`) |
| M2 | word length `= 104` | printed word is 104 chars `[V]` | `theorem highwayWord_length : highwayWord.length = 104` (kernel) | **MATCH** (archive side is a `grep`, not a proof) |
| M3 | `46 L / 58 R` | `[V]` from the archive string | `[V]` from the Lean string | **MATCH** (weak: both are counts of the same string) |
| M4 | drift vector `(-2,-2)` | encoding fixes `v = (-2,-2)` (`u -4, z 0`) — `scripts/periodic_sat.py:3` (docstring) and `:49` (code), `SUMMARY.md` §2A `[V]` | `theorem highwaySeed_check : checkCertificate highwaySeed 104 (-2,-2) 0 = true`; `HighwayFrom … 104 (-2,-2)` | **MATCH** |
| M5 | `104` rotations of the word | word length 104 → 104 rotations `[V]` | `…ROUND24…:190` "the 104 rotations of `highwayWord` at `P = 104`" | **MATCH** |
| M6 | rotation drift histogram | recomputed here from the 104-string `[V]`: `(-2,-2) 25 / (-2,2) 27 / (2,2) 27 / (2,-2) 25` | `…ROUND24…:194-199` (table): `(2,-2) 25`, `(2,2) 27`, `(-2,-2) 25`, `(-2,2) 27` | **MATCH** |
| M7 | *which* drift the Daytona SAT box fixes | `(-2,-2)`, and only that: generator line `cls.append([Z[P][0]]); cls.append([U[P][-4]])` with comment `# v = (-2,-2): u -4, z 0` `[V]` | `…ROUND24…:171-174`: "the diagonal drift `(2,−2)` — **the one the Daytona SAT box fixes**" | **DISAGREE (label, sign)** — see §2.1 |
| M8 | period minimality `104` | *no* minimality claim: `P = 104` is `s UNKNOWN` on both engine paths; six UNSAT only at `P ∈ {50,62,64,70,74,80}` | `highwayWord_no_short_period` + `highwaySeed_minimal_read_period` (no positive `q < 104`; kernel) | **NOT-COMPARABLE** — kernel statement about one seed vs box-relative existence at other periods. No contradiction is even possible here: apart from `P = 104` itself, **no tested period divides 104** (`52` was never run), so the sweep could not have contradicted minimality |
| M9 | empty period ranges | 6 UNSAT at `P ∈ {50,62,64,70,74,80}`, incomplete box, no proof object | `BP143` (lane F10): **0** `ConsistentWord` in all `134,217,664` words of periods `6…26`, `2^P` exhaustive, predicate `ConsistentWord` | **NOT-COMPARABLE** — disjoint period ranges *and* different predicates (`ConsistentWord P w` vs box-confined phase word) |
| M10 | `816,100,200 = C(40,401, 2)` | `R=100` `cells: 40401`, `states: 816100200` `[V]`; closed form `[V]` | no Lean theorem and no F9 census asserts a two-black-cell pair count | **NOT-COMPARABLE** (arithmetic is exact; there is no second measurement) |
| M11 | `T_entry` min `162`, max `248,607` at `(16,8)`/`(-17,60)` | `sweep_results.log:24,107,190,273,356` + rank-1 rows `[V]` | none | **NOT-COMPARABLE** |
| M12 | `T_entry` median `9977`, mean `10,061.9…10,570.6` | printed at all five stages `[V]` | none — **but the archive's own histograms cannot reproduce them**: median is pinned only to `[5000,10000)`, and the printed mean is admissible only to ~1 s.f. (`[6,589 … 14,261]` at `R=32`) `[V]` | **NOT-COMPARABLE** to Lean/F9; **internally UNVERIFIED** — quote `median = 9977` at your own risk (`SUMMARY.md` §6 D8 already says so) |
| M13 | configuration class | exactly **2** black cells, `radius ≤ 100` (all five stages print `black cells : 2`) `[V]` | `highwaySeed` is a **23-cell** seed (`theorem highwaySeed_size : … .length = 23`) | **NOT-COMPARABLE** — disjoint configuration classes. The sweep says nothing about the seed, the seed proves nothing about the sweep |
| M14 | five per-stage `states` (`8,923,200 … 816,100,200`) | A1 `[V]`, each exactly `C((2r+1)²,2)` `[V]` | none | **NOT-COMPARABLE** |

**Matrix totals: 6 `MATCH` · 1 `DISAGREE` · 7 `NOT-COMPARABLE` = 14 rows.**

### §2.1 The one DISAGREE, stated loudly

* **`research/BP143_CONSISTENCY_CENSUS_ROUND24.md` (lane F10, 2026-12-10) line 171** says: "the diagonal drift
  `(2,−2)` — **the one the Daytona SAT box fixes** — is realizable at heading north at `P = 8, 12, 16`".
* **The archive fixes `(-2,−2)`, not `(2,−2)`.** `scripts/periodic_sat.py` (the generator the archive names in
  §2A and whose artefacts are the archived `gen_*.log`s) hard-codes `u -4, z 0`, i.e. `v = (-2,-2)`; the same
  script's docstring says "Fixed period P and drift v = (-2,-2)". `SUMMARY.md` §2A repeats it. And the certified
  `highwayWord` itself has drift `(-2,-2)` when the Lean turn/move semantics are replayed by hand `[V]`.
* **How bad is it?** At the level of *class*, harmless: `(2,-2)` is a 90° rotation of `(-2,-2)`, and the encoding
  declares `--free-start` precisely to cover "every orbit whose drift is a diagonal `(±2,±2)`". At the level of a
  *quotable figure*, it is a plain sign error. The two classes happen to have the **same count** on this word
  (`(-2,-2)`: 25 rotations; `(2,-2)`: 25) but they are **different sets of 25 words** — BP143's own table keeps them
  apart, and only the `(-2,-2)` row is the box's drift. A co-author who copies the BP143 sentence will mislabel the
  box, and a reader who checks the drift of `highwayWord` will find `(-2,-2)`, not `(2,-2)`.
* **Verdict: `DISAGREE`.** Fix the sentence in BP143 (or add the rotation caveat inline). Do **not** "fix" the
  archive: `(-2,-2)` is right there, and the generator, the `gen_*.log`s, the `SUMMARY.md` §2A prose and the
  hand-replayed drift of `highwayWord` all agree with each other.

---

## §3 Sibling external front, deliberately kept out of §2: the `.14` box

The archive is not the only external SAT front and the campaign record cites the other one in the same breath. It is
**not** Daytona, it is not Lean, and it is not F9, so it is tabled separately — but it is the most important warning
in this note.

| # | claim | where it is made | what the cited ledger actually says | verdict |
| -: | :--- | :--- | :--- | :--- |
| S1 | "**ALL 13** complete-box diagonal-drift periods `P = 14, 16, …, 38` certified `s VERIFIED UNSAT` by `cake_lpr`" | `research/CAMPAIGN_STATE.md`, the sentence beginning "**`.14` (`192.168.1.14`, Shiro)**" (currently §"SAT / LRAT & Compute Fleet"); it points to "Ledger & proofs in `/root/sat-m1/`" | `/root/sat-m1/m1_cert_ledger.md`: **7 × VERIFIED** (`P = 14,16,18,20,22,24,26`) and **6 × FAILED** (`P = 28,30,32,34,36,38`, `checker_exit 1`). The pipeline's own last lines: `VERIFIED : 14 16 18 20 22 24 26` / `NOT VERIFIED: 28 30 32 34 36 38` (`/root/sat-m1/m1_14_38.log`, mtime `2026-12-08 20:29:37 +0800`) | **DISAGREE (13 vs 7)** — and note the file is *outside* this repository, so it is outside my ownership; I only read it |

Reading, stated conservatively: the six failures are **checker** failures, not solver failures — CaDiCaL returned
`exit 20 -> UNSATISFIABLE` and wrote an LRAT file each time, and the `cake_lpr` process was **`Killed`** (log line
`… m1_lrat_pipeline.sh: line 621: … Killed`). So `P = 28…38` are *solver-UNSAT with an unverified proof*, not
disproved. But "certified `s VERIFIED UNSAT` by `cake_lpr`" is a `\LR`-grade claim and **the cited ledger does not
support it for 6 of the 13 rows.**

---

## §4 What is NOT covered — and therefore what rests on one instrument only

### §4.1 Campaign fronts with *no* external cross-check at all

| front | why Daytona cannot touch it |
| :--- | :--- |
| **single black cell** (`SingleBlackCheck`, `SingleBlackLate`, `SingleBlackTheorem`, the `SingleBlackEarly/` cells) | the sweep hard-codes `black cells : 2`; the executable supports `--black-cells 0/1/2`, but **no `K=0` or `K=1` stage exists in `sweep_results.log`** `[V]` |
| **blank board** (`BlankHighway`, `StandardHighway` entry) | same: never run |
| **≥ 3 black cells** | never enumerated; `816,100,200` is a *pair* count |
| **every kernel claim** | the archive has no Lean content (A14). Nothing here enters, or is cited by, any Lean theorem |
| **`PeriodicWords` `native_decide` leaves, `P ≤ 38`** | the Daytona fan is `P ∈ {50,…,104}` — **disjoint**; the only `P` overlap with the native leaves is empty. The `.14` front covers `P = 14…26` *verified* (§3) |
| **`ConsistentWord` / F9 family 17, 18, 19 censuses** | different predicate and different object (clause geometry, `m86`, `cutFree`, `t`-windows); `highway` appears 0× in all ten F9 notes |
| **Case I families (`I82`, `I85`, `I91`, `I97`), Front A parity, Front B/B′, `BP14x`** | pure Lean/kernel work with no GPU analogue |
| **`P ∈ {84,88,92,96,100}`** | `no verdict` on CPU; `P96` GPU never read a CNF, `P100` GPU was mid-search at the cut (`3,655` conflicts) |
| **`P = 104`, the canonical period** | `s UNKNOWN` on both engine paths. The one period everyone cares about is the one the machine did **not** decide |

### §4.2 Fronts that rest on external computation *alone* (no kernel check, no second instrument)

1. the `100.000000 %` two-black-cell classification over `816,100,200` pairs (single GPU kernel, single run);
2. all six box-relative UNSAT verdicts (single solver race per period, no proof object);
3. the `(-2,-2)` drift-share ladder (`65.87 % → 95.99 %`) and every histogram bucket;
4. the F9 family censuses (`F9_ROUND29…38`), which are the only evidence for their own numerals;
5. the 7 verified `.14` periods, whose only check is `cake_lpr` on one machine (§3);
6. every "measured, not kernel" row in the preprint deltas that carries a `[D]` tag.

### §4.3 The box is complete only for `P ≤ 20` — a quantified caveat

A period-`P` diagonal orbit satisfies `|z| ≤ P/2` and `-(P/2+2) ≤ u ≤ P/2-2` (stated in
`/root/sat-m1/m1_cert_ledger.md` §"What each row certifies", and the criterion the ledger itself uses). Daytona used
`z ∈ [-10,10]` (21 values) and `u ∈ [-20,12]` (33 values):

| `P` | `z` range needed | `z` values needed | covered by Daytona | `u` range needed | `u` values needed | covered by Daytona |
| ---: | :--- | ---: | ---: | :--- | ---: | ---: |
| 50 | `[-25,25]` | 51 | 21 = **41.2 %** | `[-27,23]` | 51 | 33 = **64.7 %** |
| 80 | `[-40,40]` | 81 | 21 = **25.9 %** | `[-42,38]` | 81 | 33 = **40.7 %** |
| 104 | `[-52,52]` | 105 | 21 = **20.0 %** | `[-54,50]` | 105 | 33 = **31.4 %** |

So each of the six UNSAT verdicts excludes words whose orbit leaves a box that is *strictly smaller than the orbit's
own possible range*. That is why rule §0-2 exists, and why the correct sentence is "`P` is UNSAT inside
`z∈[-10,10], u∈[-20,12]`", never "no period-`P` highway".

### §4.4 Archive growth stalled at the shutdown, not later

`DAYTONA_SHUTDOWN_DONE.txt` = `2026-12-08T15:45:46Z`; `last_sync_attempt.txt` = `2026-12-08T15:44:43Z`; nothing in
the directory has a *measurement* timestamp after that. Everything dated 12-09 (`SUMMARY.md`, R19–R23) is audit prose
written on this machine about bytes pulled off the box during the shutdown window. **There is no landing zone for new
GPU data; the instrument is gone, and no file in the archive says a replacement was provisioned.**

---

## §5 Reproducibility block

All commands assume `cd /root/langtonsant/research/daytona-2026-12-08`. Status legend: **R** = regenerable here and
now, text-only; **P** = regenerable in principle, needs a resource this checkout lacks; **X** = cannot be regenerated
from what survives.

| figure | command | status |
| :--- | :--- | :-: |
| 42 artefacts, two copy batches, newest-by-mtime | `ls -1 sat-logs \| wc -l` → `38`; `find . -type f -printf '%T@ %TH:%TM:%TS %s %p\n' \| sort -n \| tail -1` → `SUMMARY.md` (this second command also lists the prose files, which is why the newest hit is prose) | **R** |
| frozen measurement bytes | `sha1sum sweep_results.log sat_results.log` → `9d4b9cda…`, `a4896f64…` | **R** |
| five stage `states` / `steps` / `wall` / `Mstep/s` | `grep -n '^states\|^steps executed\|^wall time\|^black cells\|^max steps' sweep_results.log` | **R** |
| `states = C((2r+1)²,2)`, `Σ drift = Σ histogram = states` | 20-line `python3` block in `DAYTONA_CROSSCHECK_ROUND20.md` §2.4 (verbatim) | **R** |
| verdict tally `6 / 0 / 1` over 7 `^s ` lines | `grep -H '^s ' sat-logs/*.out` | **R** |
| `21 START / 13 DONE / 8 no-DONE` | `grep -c 'START ' sat_results.log; grep -c 'DONE ' sat_results.log; comm -23 <(grep 'START ' sat_results.log \| awk '{print $4}' \| sort -u) <(grep 'DONE ' sat_results.log \| awk '{print $4}' \| sort -u)` | **R** |
| `Σ` of the six UNSAT `elapsed = 85,819 s` | `grep -o 'elapsed=[0-9]*s result=s UNSATISFIABLE' sat_results.log` then add | **R** |
| CNF headers (9 gen logs + `P80`/`P84`/`P104` from solver transcripts) | `cat sat-logs/gen_*.log`; `sed -n '18p' sat-logs/P80_kissat.out sat-logs/P84_kissat.out sat-logs/p104_cpu_kissat.out`; `sed -n '23p' sat-logs/p104_parafrost.out` | **R** |
| word identity vs Lean | `grep -h '^canonical word' sweep_results.log \| awk '{print $4}' \| sort -u` and compare with the string literal at `StandardHighway.lean:38` (text read) | **R** |
| word length / `L:R` / drift / rotation histogram | replay the Lean turn-move semantics on the string (11-line `python3`, printed in §5.1) | **R** |
| top-50 block digests, `R=80 ≡ R=100` | `python3` over the five `rank … class` blocks, header + 50 rows + trailing `\n` (the range that reproduces `d797f401c38d …`) | **R** |
| shutdown / last-sync / ALL-DONE intervals `155 s`, `63 s` | `tail -1 sweep_results.log`; `cat DAYTONA_SHUTDOWN_DONE.txt last_sync_attempt.txt` | **R** |
| `T_entry` median `9977` / mean `10xxx` | — | **X** — needs the per-pair `T_entry` dump, which is not archived; the histograms pin the median only to `[5000,10000)` |
| host vCPU count / RAM limit | — | **X** — needs `nproc` / `cpu.max` / `memory.max` / the Daytona spec record; `target_cpu=14` is a scheduler *input* |
| cause of the `≈15:24Z` kill cluster; `queued_P=29` | — | **X** — needs the launcher script and `dmesg`/`journalctl`; neither is archived |
| the six UNSAT verdicts themselves | `python3 scripts/periodic_sat.py P 10 -20 12 out.cnf --free-start --plain` regenerates the **CNF** (generator archived, 138 lines); then any Kissat/CaDiCaL | **P** — no `.cnf` is archived, so the archived runs cannot be replayed bit-for-bit; the generator is available and the flags are documented |
| the `P=64`, `P=74` verdicts | same, but the deciding solver is unidentified | **X** for reproduction *as recorded* (CaDiCaL version UNVERIFIED); **P** for a fresh decision |
| the 5-stage GPU sweep | kernel source **is** archived: `artifact/frontiers-2026-12-08/tools/cuda-ant/{ant_gpu.cu,Makefile,README.md}` (53,755 / 1,912 / 17,387 B; `md5` of the `.cu` = `4b404514c871ecbd33b8c0dd313c08fe`, identical to `scratch-codex/cuda-ant/ant_gpu.cu`) | **P** — needs an `sm_120` GPU with ≥ 31 GiB; `make cpu` exists for small radii (`--radius 4 --black-cells 2 --max-steps 200000`), which I did **not** build or run (§9) |
| the `C(40401,2)` identity, all bucket sums, all quoted percentages | arithmetic on the log bytes | **R** |

### §5.1 The one command block this note reads off its own numbers

```bash
cd /root/langtonsant
python3 - <<'PY'
import re,hashlib
arch=open('research/daytona-2026-12-08/sweep_results.log').read()
words=[l.split(':',1)[1].strip() for l in arch.split('\n') if l.startswith('canonical word')]
lean=re.search(r'"([LR]{50,})"',open('StandardHighway.lean').read()).group(1)
print(len(words), len(set(words)), set(words)=={lean})            # 5 1 True
w=words[0]; print(len(w), w.count('L'), w.count('R'))             # 104 46 58
mv={0:(0,1),1:(1,0),2:(0,-1),3:(-1,0)}
def drift(s):
    x=y=d=0
    for c in s:
        d=(d-1)%4 if c=='L' else (d+1)%4
        dx,dy=mv[d]; x+=dx; y+=dy
    return (x,y)
from collections import Counter
print(drift(w), dict(Counter(drift(w[i:]+w[:i]) for i in range(104))))
# (-2, -2) {(-2,-2):25, (-2,2):27, (2,2):27, (2,-2):25}
PY
```

### §5.2 The commands behind the two "false in the newest file" findings

```bash
cd /root/langtonsant/research/daytona-2026-12-08
grep -n '213950\|210664' sweep_results.log      # → :287,:288 (R=80) and :370,:371 (R=100) ONLY — never R=64
stat -c '%s' sat-logs/P96_parafrost.out         # → 51
cat sat-logs/P96_parafrost.out                  # → WARNING - cannot map to cores/SM due to unknown SM
```

---

## §6 Campaign-record audit — claims the archive does not support

Each row quotes the claim, gives the archive's answer, and grades the defect. **None of these changes a count, a
histogram, a digest or a verdict; none touches a Lean claim.** Fixing them is prose work, and it is *not* this
lane's file to edit.

| # | claim (quoted) | archive says | grade |
| -: | :--- | :--- | :--- |
| C1 | `CAMPAIGN_STATE.md`, Daytona §: "All stages `R = 32, 50, 64, 80, 100` (**`1024×1024`**, `max_steps = 500,000`)" | `sweep_results.log` prints `board : 512 x 512` for `R=32/50/64` and `1024 x 1024` only for `R=80/100` `[V]` | **wrong** (structural). Harmless physically — a radius-64 disc fits in 512² — but the sentence is false as written, and `SUMMARY.md` §2B prints it correctly |
| C2 | same §: "`T_entry` min `162` / **median `9,977`** / **mean `10,061.9`** / max `248,607`" | `min`, `max` reproduce (`:24,:107,:190,:273,:356` + rank-1 rows) `[V]`. `median = 9977` is pinned by the histograms only to `[5000,10000)`; the printed mean is admissible only to ~1 s.f. (`[6,589 … 14,261]` at `R=32`) `[V]` | **2 of 4 figures UNVERIFIED**; `SUMMARY.md` §6 D8 already says exactly this, so the campaign state has not absorbed its own summary |
| C3 | same §: "Remaining SAT obligation: `P = 100` and `P = 96` (RTX 5090 ParaFROST, **both started**, neither returned a verdict before shutdown)" | `P96_parafrost.out` is 51 B — the solver **never read a CNF**, so it produced no search at all `[V]`. `SUMMARY.md` §6 D13 insists these two must be kept apart ("untested" vs "unfinished") | **wrong** — conflates two different failures |
| C4 | `research/PREPRINT_V10_DELTA_DRAFT.md:164`, `…V3.md:246`, `…V4.md:295`, `…V5.md:545`: "the **certified** configuration count … `816,100,200` … **certified** configurations at `R = 100`" | the archive calls this "supports — it does not prove", and no proof object exists. "Certified" reads as `\LR`/`\K`; it is plain enumeration output | **over-claim** — replace with "enumerated" |
| C5 | `scratch-codex/sat-c2c/c96/PLAN.md:19`: "six are already **certified UNSAT** in the same box" | the six are `\SAT`-grade with no retained LRAT/LPR (`SUMMARY.md` §4.3, §0-3) | **over-claim** — same fix |
| C6 | `CAMPAIGN_STATE.md`: "**ALL 13** complete-box diagonal-drift periods … certified … by `cake_lpr`" | its own cited ledger: 7 VERIFIED, 6 FAILED (§3 S1) | **wrong (13 vs 7)** — and the citation points at the refutation |
| C7 | `CAMPAIGN_STATE.md`, Daytona §: "RTX 5090 + **16 EPYC vCPUs + 128 GiB RAM**" | archive has `AMD EPYC 9654 96-Core` (vendor string), `253 GB` (`/proc/meminfo`, not namespaced), `target_cpu=14` (a scheduler input). No `nproc`, no cgroup line. **Not adjudicable** `[V]` | **UNVERIFIED** — quote the log line, not the prose |
| C8 | `SUMMARY.md` (current 487-line state, unaudited): `:26` "`P100_parafrost.out` is **33.7 s** older" | `:12` of the same file says **33.13 s**. `33.720 s` is the delta against the stamp's *mtime*; `33.129 s` against the stamp content. The file mixes the two clocks inside one parenthetical `[V]` | **internal 0.591 s disagreement** |
| C9 | `SUMMARY.md:366` §6 D3 heading: "… although the solves **clearly ran to completion of their budget**" | false for `P96_parafrost.out` (51 B, SM-mapping warning, CNF never read) `[V]`; contradicted by the same file's D13 | **false clause, survives R23-4** |
| C10 | `SUMMARY.md:401`: "**All extremal `T_entry` values** in this archive are already present at `R = 64`" | `213,950` and `210,664` occur only in the `R=80` and `R=100` blocks (`:287,:288,:370,:371`) `[V]`; `R=64`'s top-50 stops at `172,757` | **false clause** — the true statement is the *maximum* (`248,607`) is already present at `R=64` |
| C11 | `SUMMARY.md:175` §3B heading: "all **seven** `DONE` elapsed values recompute exactly" | the log has **13** `DONE` lines (6 junk `2 s` + 7 real); the seven are the non-junk subset `[V]` | **misleading denominator** (R23-10) |
| C12 | `SUMMARY.md:363` §6 D2: "`seq 36 2 102` (the sweep range in `scratch-codex/sat_sweep.sh`)" | that script drives `cryptominisat5` on `sweep_$P.cnf` (`grep -c cryptominisat5` = 1) and cannot have produced `sweepL_<P>.cnf` or a `[SCHED]` log `[V]` | **wrong citation** (R19 N-7, still present) |
| C13 | `SUMMARY.md` §4.3 / D4: "`P = 104` has **no verdict** anywhere in this archive on either engine" | the archive does contain one `P=104` status line: `s UNKNOWN` (`p104_parafrost.out:1213`) `[V]`. "No verdict" and "a solver returned `UNKNOWN`" are different records | **imprecise** — say "no decision" |

What the campaign record gets **right**, and what I therefore do not touch: `816,100,200 = C(40401,2)`; the five
`states`; `8,719,929,573,884` / `14,486,870,880,757` ant steps; `100.000000 %` with all four non-standard counters `0`;
`22.27 min` logged GPU wall (and `23.03 min` stamp-to-stamp); the `6 UNSAT / 0 SAT / 1 UNKNOWN` tally; `Σ = 85,819 s`;
the shutdown stamp and its two bracketing intervals; `≤ 70` coordinate bound; `48–50` gen-log sizes; `R=80 ≡ R=100`;
the `18 → 20` bucket change at `R=80`; `P=80/84/104` CNF headers; the CaDiCaL `UNVERIFIED` disclosure.

---

## §7 The one paragraph a co-author may quote

> On 2026-12-07/08 a single NVIDIA RTX 5090 (sm\_120, 170 SMs, 31.4 GiB) with a scheduler configured for 14 CPUs
> exhaustively enumerated all **816,100,200** unordered pairs of black cells of radius ≤ 100 — `C(40,401,2)`, reached
> in 808.926 s at `8,719,929,573,884` executed ant steps — and classified **100.000000 %** of them as locking into the
> standard 104-step highway, with `locked, other word = locked, other drift = timeouts = boundary hits = 0` at every
> one of the five nested radii; the canonical word it printed is **byte-identical** to the kernel-certified
> `StandardHighway.highwayWord`, whose length `104` is a theorem and whose 104-step trace is certified at drift
> `(-2,-2)`, and a bounded-box SAT sweep on the same machine returned **six `s UNSATISFIABLE`, zero
> `s SATISFIABLE`, one `s UNKNOWN`** at `z ∈ [-10,10], u ∈ [-20,12]`, drift `(-2,-2)`, `--free-start --plain`, with
> **no proof object retained**.

**DOES-NOT-LICENSE:** the paragraph above does **not** license "proved", "certified", "verified", "the 104 period is
unique", "no highway of period `P` exists" (the box is complete only for `P ≤ 20`), any statement about **one** black
cell, **three or more** black cells, the blank board, unbounded `ℤ²`, non-diagonal drifts, or other turn rules; it
does **not** license "the GPU checked the Lean development" (no Lean content is in the archive, and the only bridge is
a string identity plus a `--self-test` that is not archived); it does **not** license quoting the five `Mstep/s`
figures or `22.27 min` as uncontended machine cost (a ParaFROST search was resident on the same GPU for 100 % of the
campaign, and the penalty is unmeasured); and it does **not** license `median = 9977`, `mean = 10,061.9`, the host's
"16 vCPUs / 128 GiB", or the CaDiCaL version — those four are `UNVERIFIED` on this evidence.

---

## §8 Extension protocol — how the next round adds to this note without rewriting it

1. **Do not renumber.** Sections are `§0`…`§9`; new material goes into a new `§10`, `§11`, … and is appended below
   `§9`. Each new section starts with its own snapshot line: `snapshot: <newest file> <mtime> <bytes> <sha1>`.
2. **If the archive grows** (a new sync, a re-enabled box), update **only** the header table's snapshot-boundary row
   and add a `§10` delta table; do not edit `§1`–`§7`. If the new datum contradicts a row here, add a row to `§10`
   that names the superseded row by ID (e.g. "supersedes A3: `P=96` now has a verdict") rather than editing it.
3. **If a Lean/F9 file moves**, re-run the `§5.1` block first: it touches `StandardHighway.lean:38` by pattern
   (`"([LR]{50,})"`), so a shifted line number does not break it. If the pattern stops matching, the 104-word bridge
   is broken — record that as a `§10` row rather than silently dropping M1–M6.
4. **Keep the three statuses honest.** A figure is quotable only if some command in `§5` prints it. If a future lane
   cannot re-run the command, it must add the row to the `X` column, not delete the figure.
5. **Never edit `research/daytona-2026-12-08/`.** It is a synced external archive; corrections are issued *about* it,
   in `research/`, as this note and the R19–R23 chain do.
6. **Do not raise the trust grade.** No amount of prose auditing makes a `\SAT` row `\LR`. Only a retained, checked
   LRAT/LPR object does that, and none exists here.

---

## §9 This note's own limits

* Compiled nothing, ran no solver, generated no CNF, built no `ant_cpu`. The archived GPU kernel *could* be built and
  self-tested (`make cpu` in `artifact/frontiers-2026-12-08/tools/cuda-ant/`), and a radius-4 CPU scan would take
  seconds; I deliberately did not, because this lane is text-only and must not create files inside the repo. That
  means the `--self-test` claim in the kernel README ("byte-identical to `StandardHighway.highwayWord`") is
  **UNVERIFIED as a program run** — I verified the stronger, cheaper thing, string identity between the two sources.
* §2's `MATCH` verdicts are matches between *two texts*, not between a proof and a measurement. The only kernel
  proposition in the table is `highwayWord_length = 104` (M2) and the certificate theorems behind M4/M8; I did not
  open their `.olean`, did not `#print axioms`, and do not assert their axiom sets here.
* §3 and §6-C6/C7 cite files **outside** `research/daytona-2026-12-08/`: `research/CAMPAIGN_STATE.md`,
  `research/BP143_CONSISTENCY_CENSUS_ROUND24.md`, `research/PREPRINT_V10_DELTA_{DRAFT,V3,V4,V5}.md`,
  `scratch-codex/sat-c2c/c96/PLAN.md`, `scripts/periodic_sat.py`, `StandardHighway.lean` (text),
  `artifact/frontiers-2026-12-08/tools/cuda-ant/*`, and `/root/sat-m1/{m1_cert_ledger.md,m1_14_38.log}`. Every one
  was opened read-only and exists as cited; the `/root/sat-m1/` pair is outside the repository and outside this
  lane's ownership, and is quoted only because `CAMPAIGN_STATE.md` points at it as its own evidence.
* Nothing in this file is a claim about Langton's Ant. It is a claim about what one stopped GPU box did, what it
  printed, and what those printouts do not entitle anyone to say.

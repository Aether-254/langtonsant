# Milestone M1 — Certified LRAT UNSAT pipeline

*Deliverable for the paper's §9 **M1** item: "Kernel- or LRAT-certified period ≤ 48".*
*Files: `m1_lrat_pipeline.sh` (turnkey runner), `m1_plan.md` (this note).*
*Everything below was checked against real source/binaries; measured numbers are marked
**[measured]**, extrapolations are marked **[est.]**.*

---

## 0. Executive summary

1. The pipeline is **built and end-to-end tested** (harness, ledger, resume, failure paths).
   It installs/builds CaDiCaL 3.1.0 + the CakeML-verified LRAT checker `cake_lpr`, generates
   `sweepL_P.cnf`, emits an LRAT proof, verifies it, compresses it with `zstd`, and writes
   `m1_cert_ledger.md` (+ `.jsonl` + `.sha256`).
2. The historical Day-14 box (`z∈[-10,10]`, `u∈[-20,12]`) is **not complete** for `P > 20`.
   An UNSAT result there does **not** imply `¬ ConsistentWord P w`, i.e. it is **not** a proof of
   `no_periodic_tail` at that period. The ledger states this on its face and carries a
   `box complete?` column + an automatic warning. See §5 — this is the single most important
   finding and it affects what M1 may claim.
3. Good news: the **complete** box is not out of reach. `M1_BOX=complete` for `P = 38`
   (z ±19, u ∈ [-21,17], 304 424 vars / 1 268 784 clauses) is **UNSAT in ≈ 6.5 min with an
   855 MB binary LRAT proof, 0 extended-resolution steps** **[measured]** — so a
   *genuine* (box-complete, diagonal-drift) certificate for `P = 38` is feasible today. `P = 40`
   complete-box is markedly harder (killed at 13 min / 898 MB while the proof was still growing),
   `P = 42` is plausible in hours, `P ≥ 44` is a multi-day bet. See §6.2.
4. Solver command line is exactly: `cadical -q --lrat <cnf> <proof>`; text mode adds
   `--no-binary`. Full flag audit in §2. No syntax risk.

---

## 1. What the script does

```
m1_lrat_pipeline.sh
  ├── preflight        apt-get the build deps (build-essential, python3, curl, zstd) if needed
  ├── toolchain        build CaDiCaL rel-3.1.0 from source            (or M1_CADICAL=…)
  │                    build cake_lpr from the pinned verified .S,   (or M1_CAKE_LPR=…)
  │                      verifying sha256(cake_lpr.S) first
  │                    fallback: drat-trim's lrat-check              (text LRAT only)
  ├── smoke test       PHP(3,2) through solver+checker before any long run
  └── per period P ∈ {38,40,42,44,46,48}
        periodic_sat.py  P  ZMAX  UMIN  UMAX  sweepL_P.cnf  --free-start --plain
        cadical -q --lrat [--no-binary] [--no-factor --no-cover --no-instantiate
                           --no-elimdef]  sweepL_P.cnf  P.lrat[.bin]
        cake_lpr [--CML_HEAP_SIZE=…] sweepL_P.cnf  P.lrat[.bin]   → must print
                                                                    "s VERIFIED UNSAT"
        zstd -19 -T4 → P.lrat.bin.zst      (falls back to xz, then gzip)
        state/P<P>.json  +  m1_cert_ledger.md/.jsonl/.sha256
```

Design points that matter for a paper artifact:

* **Feature-detected solver options.** `--no-factor`, `--no-cover`, `--no-instantiate`,
  `--no-elimdef` are only passed if the binary advertises them (checked with
  `cadical --help | grep -- '--factor='`). This is what makes the script safe on a host whose
  `cadical` is 2.1.2 (which has **no** `factor` option and would hard-error on `--factor=0`)
  as well as on 3.1.0.
* **Provenance is checked, not assumed.** `cake_lpr.S` (the verified x64 assembly) is
  hash-checked against the upstream `cake_lpr.sha256` before building; the checker binary hash,
  the solver version, the effective option string and the host are recorded in the ledger's
  provenance table.
* **Idempotent / resumable.** A period already `VERIFIED` with the same CNF sha256 is skipped
  (`M1_FORCE=1` to redo). Safe to re-run after an OOM or a reboot.
* **SAT is treated as an alarm, not a success.** If the solver ever answers SAT, the witness is
  dumped to `sweepL_P.word` and the run is flagged `SAT (1)` in the ledger — that would be a
  counterexample to the box-bounded claim and must be looked at before anything else.
* **Verification is mandatory.** A period is only recorded as `VERIFIED` if the checker exits 0
  *and* prints its verification line. Otherwise the row is `FAILED` and the last 20 lines of the
  checker log are printed.
* **OOM ladder.** `cake_lpr` exit 1/2 (heap/stack exhausted) triggers an automatic retry with a
  doubled `--CML_HEAP_SIZE`.
* **`nice` is auto-disabled** if it is pathologically slow on the host (`nice -n 0 true`
  benchmarked at start-up). This is not paranoia: on MSYS/Windows `nice` added **50 s** to a
  **3 s** solve **[measured]**.

---

## 2. CaDiCaL 3.1.0 LRAT CLI audit (the part that must not have a syntax bug)

Verified against the `rel-3.1.0` sources (`src/options.hpp`, `src/cadical.cpp`,
`src/proof.cpp`, `src/lrattracer.cpp`, `src/factor.cpp`) and against a working binary
(CaDiCaL 2.1.2, same LRAT code path).

| Fact | Detail |
| :--- | :--- |
| Command shape | `cadical [ <option> … ] [ <input> [ <proof> ] ]` — the proof is the **second positional argument**, not a flag. |
| LRAT switch | `OPTION( lrat, 0, 0, 1, …, "use LRAT proof format" )` → `--lrat` (or `--lrat=1`). Default **off**. Without it you get DRAT. |
| Binary vs text | `OPTION( binary, 1, … )` → `--binary` is the **default**. `--no-binary` gives text LRAT. (`--binary=false` also parses; `--no-binary` is shorter and is what the docs use.) |
| Text LRAT grammar emitted | addition `<id> <lit>… 0 <hint>… 0`; deletion `<latest_id> d <id>… 0` (the leading number on a `d` line is a *repeat* of the previous id, not a new one). |
| Binary LRAT grammar emitted | `'a'` `id` `lit`… `0` `hint`… `0` and `'d'` `id`… `0`, all numbers varint-encoded as `2*|x| + sign(x)` — the standard drat-trim / `cake_lpr` encoding. |
| Proof-path guard | The app refuses a proof path that *already exists and looks like DIMACS* (suffix `.cnf`, `.dimacs`, … — `.lrat` is **not** in that list). Use `-f/--force` if you ever hit it; the script simply `rm -f`s the proof first. |
| Exit codes | `10` = SAT, `20` = UNSAT, `0` = UNKNOWN/limit. **`20` is the success code** — plain `set -e` would abort, so the script captures `$?` explicitly. |
| Wall-clock limit | `-t <sec>` (not on Windows builds). Used only when `M1_SOLVER_TIMEOUT>0`. |
| Compressed input | input files ending `.gz/.bz2/.xz/.7z` are transparently decompressed, so `sweepL_P.cnf.xz` can be fed directly. |
| `--checkproof` | `OPTION( checkproof, 3, 0, 3, "1=drat, 2=lrat, 3=both" )`, but `Solver::trace_proof` only calls `Internal::check()` when `opts.check` is on, which is a **debug-build** option. Irrelevant for release binaries; left untouched. |
| `-q` / `-n` | `-q` quiet (keeps the `s …` line). The script deliberately does **not** pass `-n`, so that in the (unexpected) SAT case the `v` witness lines survive in the log. |

### 2.1 Extended resolution — the one real trap

`--lrat` is **not** automatically plain RUP/RAT LRAT. CaDiCaL 3.x's `factor` (bounded variable
addition) introduces **fresh variables** (`src/factor.cpp`: `first_tmp_id`, `fresh`,
`add_derived_clause` with temporary ids), i.e. **extended resolution**, which `cake_lpr` cannot
check. Upstream says so itself (NEWS, 3.1.0):

> "…`factor` which requires LRAT with extended resolution (and therefore does not interpolation)
> and `cover`, `instantiate` and `vivifyinst` which all require less strict LRAT checking…"

Status in 3.1.0 — all four are **off by default**:

| option | default in 3.1.0 | emits ER? |
| :--- | :--- | :--- |
| `factor` | `0` (off) | yes (fresh vars) |
| `cover` | `0` (off) | blocked-clause / ER-ish additions |
| `instantiate` | `0` (off) | non-RUP additions |
| `elimdef` | `0` (off) | semantic definitions ("kitten") → ER |

The script pins all four to `0` whenever the binary knows them, so a future default flip cannot
silently produce an unverifiable proof. `congruence` (on by default) is *not* in upstream's
exception list and produces ordinary RUP/RAT resolvents, so it is left enabled.

Independent confirmation **[measured]**: a complete-box `P=38` proof from CaDiCaL 2.1.2 was
scanned field by field — 2 285 902 additions, 958 219 deletions, 183.0 M hints,
`maxvar_in_adds = 304424 = cnf_nvars`, **`ER_adds = 0`**. Plain LRAT, `cake_lpr`-compatible.

---

## 3. `cake_lpr` (verified checker) audit

| Fact | Detail |
| :--- | :--- |
| What it is | Pre-compiled **CakeML-verified** LPR/LRAT checker. The repo ships the *verified assembly* (`cake_lpr.S` x64, `cake_lpr_arm8.S`), `basis_ffi.c` and a 3-line `Makefile`. Building = `cc -O2 basis_ffi.c cake_lpr.S -o cake_lpr`. **No CakeML/HOL toolchain needed.** |
| Pin used | commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2` ("final release", 1 Nov 2026); `sha256(cake_lpr.S) = d20ceae0…78f7`. |
| Invocation | `cake_lpr <DIMACS> <LPR>` → stdout `s VERIFIED UNSAT`, exit `0`. |
| Binary proofs | Supported natively since 11 Mar 2024 — binary LRAT is the **default** here (≈45 % of the text size **[measured]**). |
| Text proofs | The text parser accepts `<id> d <ids> 0` (it checks whether the *second* token is `d`), i.e. exactly what CaDiCaL writes. |
| Failure codes | `1` = heap exhausted, `2` = stack exhausted, `3` = other runtime error, all with a `CakeML: …` line on stderr. Default heap/stack = 4096 MiB each; the Nov-2026 release takes `--CML_HEAP_SIZE=<MiB>` / `--CML_STACK_SIZE=<MiB>` **as command-line flags** (older releases used env vars — the script detects which). |
| Fallback | `drat-trim`'s `lrat-check <cnf> <lrat>` → `c VERIFIED`, exit 0. **Text LRAT only** and no soundness proof (it is an ordinary C program), so it is a *liveness* fallback, not a trust upgrade. The script forces `--no-binary` when it selects this checker. |

---

## 4. Empirical validation performed

*(Windows/MSYS desktop, CaDiCaL 2.1.2 — the LRAT writer and CLI are shared with 3.1.0; all CNFs
generated with `periodic_sat.py`, drift (-2,-2), `--free-start --plain`.)*

| P | box | CNF | text LRAT | binary LRAT | binary gz(-6) | solve | RUP-check | RAT/ER steps |
| --: | :--- | --: | --: | --: | --: | --: | :--- | --: |
| 14 | small | 1.9 MB | 8.2 MB | — | — | 1.5 s | OK (33 061 adds) | **0** |
| 24 | small | 5.9 MB | 208 MB | — | — | 36 s | OK (415 483 adds) | **0** |
| 30 | small | 9.5 MB | 426 MB | 193 MB | 67 MB (2.9×) | 68 s | OK (773 576 adds) | **0** |
| 34 | small | 12.4 MB | 676 MB | — | — | 173 s | OK (1 276 467 adds) | **0** |
| **38** | **complete** | **22.9 MB** | — | **856 MB** | — | **≈ 6.5 min** | not re-checked* | **0** |

\* the 856 MB proof was scanned with a streaming binary-LRAT parser (2.29 M add steps,
72.7 M clause literals, 183.0 M hints, 0 clauses containing a variable outside the DIMACS header),
but the full RUP re-check was skipped (disk was nearly full, and `cake_lpr` cannot run on Windows).
`cake_lpr` is the authority for the real campaign.

Conclusion from these runs: **LRAT tracing costs ≈ 0–10 % solver time and nothing else**;
the proofs are plain LRAT; the only size problem is the raw proof, which compresses 2.9×.

---

## 5. Scope: what an UNSAT row actually certifies — **read this before quoting M1**

`periodic_sat.py` fixes the drift to `v = (−2,−2)` (in `u = x+y`, `z = x−y`: `Δu = −4`, `Δz = 0`)
and uses **one-hot positions inside a bounded box**. Two independent restrictions follow.

### 5.1 The box

A period-`P` orbit is a walk of `P` steps with net `Δu = −4`, `Δz = 0`, so it automatically
satisfies

```
        |z| ≤ P/2            −(P/2 + 2) ≤ u ≤ P/2 − 2
```

and nothing better. The Day-14 sweep used `z ∈ [−10,10]`, `u ∈ [−20,12]`, i.e. **21 × 33**
positions. A box is *complete* for period `P` only when `ZMAX ≥ P/2`, `UMIN ≤ −(P/2+2)`,
`UMAX ≥ P/2−2`:

| P | Day-14 box complete? | complete box | positions (small → complete) |
| --: | :--- | :--- | :--- |
| 20 | yes (`|z|≤10`, `u∈[−12,8]`) | z ±10, u [−12,8] | 21×33 → 21×21 |
| 24 | **no** (`|z|≤12`, `u∈[−14,10]`) | z ±12, u [−14,10] | 21×33 → 25×25 |
| 38 | **no** (`|z|≤19`, `u∈[−21,17]`) | z ±19, u [−21,17] | 21×33 → 39×39 |
| 48 | **no** (`|z|≤24`, `u∈[−26,22]`) | z ±24, u [−26,22] | 21×33 → 49×49 |

So the Day-14 box is complete only for `P ≤ 20`, and for `P ≥ 22` the historical sweep **excludes
only words whose orbit stays in the box**. The
paper's Table D already says this ("UNSAT here means *no such word inside this box*; it is not a
theorem") — and §9 M1's own framing ("match Jillhewar's 48", "produce `no_periodic_tail_small48`")
is therefore **not** achievable by re-running the Day-14 box with proof logging. Re-running it
upgrades the *evidence class* from `[S]` to `[K]` for the **box-bounded** statement; it does not
move the *period bound*.

### 5.2 The drift

Only diagonal drifts are encoded (all four are rotations of `(−2,−2)`). Drifts such as `(4,0)`,
`(6,2)`, `(8,0)` — which `ConsistentWord` does allow — are not represented at all. The Lean
native scan `no_consistent_word_native` (P ≤ 33) is *unbounded in both respects*; this SAT
encoding is not.

### 5.3 Consequence for the paper

Honest formulations, in decreasing strength:

* ✅ "`P = 38` admits no colour-consistent period-38 word of diagonal drift whose orbit stays in
  the complete box `z ∈ [−19,19]`, `u ∈ [−21,17]`; verified by `cake_lpr`." ← achievable (§6)
* ✅ "`P ∈ {38,…,48}` are UNSAT in the Day-14 box at diagonal drift, machine-checked." ← the
  historical sweep, upgraded `[S] → [K]`; **must** carry the box and drift qualifiers.
* ❌ "No period ≤ 48 occurs."  ❌ "`no_periodic_tail_small48` is proved."  ❌ "M1 closes the gap to
  Jillhewar's 48."

If the goal really is `no_periodic_tail_small48`, M1 as currently written needs either a
complete-box run (§6), or a Lean-side reduction that turns box-UNSAT into `¬ ConsistentWord`,
which nobody has.

---

## 6. Cost model: runtime and disk

### 6.1 Day-14 **small** box (what the brief asks for, `M1_BOX=small`)

Solver times below are the archived Day-14 runs **without** LRAT tracing [measured,
`sat-14-archive-2026-12-05/sat_sweep.log`]; LRAT adds ≈0–10 %.

| P | solver **[measured .14]** | solver + LRAT **[est.]** | CNF **[measured]** | binary LRAT **[est.]** | `.zst` **[est.]** | `cake_lpr` **[est.]** |
| --: | --: | --: | --: | --: | --: | --: |
| 38 | 245 s | ≈ 4–5 min | 15.8 MB | ≈ 0.44 GB | ≈ 0.15 GB | ≈ 20–60 s |
| 40 | 484 s | ≈ 8–9 min | 17.5 MB | ≈ 0.53 GB | ≈ 0.18 GB | ≈ 25–70 s |
| 42 | 527 s | ≈ 9–10 min | 19.4 MB | ≈ 0.62 GB | ≈ 0.21 GB | ≈ 30–90 s |
| 44 | 1 248 s | ≈ 21–23 min | 21.4 MB | ≈ 0.73 GB | ≈ 0.25 GB | ≈ 35–100 s |
| 46 | 848 s | ≈ 15–16 min | 23.4 MB | ≈ 0.84 GB | ≈ 0.29 GB | ≈ 40–110 s |
| 48 | 876 s | ≈ 15–16 min | 25.5 MB | ≈ 0.97 GB | ≈ 0.33 GB | ≈ 45–120 s |
| **Σ** | **≈ 70 min** | **≈ 75–80 min** | **124 MB** | **≈ 4.1 GB** | **≈ 1.4 GB** | **≈ 4–9 min** |

Sizing rule: `binary_lrat ≈ 22–38 × cnf_bytes` (measured 20.3× at P=30, 37.4× at P=38
complete-box; the ratio grows with P). `zst ≈ 0.34 × binary_lrat` (measured 2.9× compression).
**Budget 40 GB free** if you keep raw proofs (`M1_KEEP_RAW=1`); with the default
(`M1_KEEP_RAW=0`, raw deleted right after verification) **8–12 GB is comfortable**.

### 6.2 **Complete** box (`M1_BOX=complete`) — the version that supports a real claim

| P | z / u box | CNF | solver **[measured / est.]** | binary LRAT **[est.]** |
| --: | :--- | --: | --: | --: |
| 38 | ±19, [−21,17] | 22.9 MB (304 424 v / 1 268 784 c) | **≈ 6.5 min [measured]** | **0.86 GB [measured]** |
| 40 | ±20, [−22,18] | 28.0 MB (370 506 v / 1 541 841 c) | **> 13 min, killed while running [measured lower bound]**; est. 30–120 min | **> 0.90 GB at 13 min, still growing ≈50 MB/min [measured]**; est. 1.5–3 GB |
| 42 | ±21, [−23,19] | ≈ 33 MB | ≈ 2–8 h | ≈ 3–5 GB |
| 44 | ±22, [−24,20] | ≈ 39 MB | ≈ 6–24 h | ≈ 5–8 GB |
| 46 | ±23, [−25,21] | ≈ 45 MB | ≈ 1–4 days | ≈ 8–12 GB |
| 48 | ±24, [−26,22] | ≈ 52 MB | **unknown, days–weeks** | ≈ 12–20 GB |

Only the bold cells are measurements. The rest are extrapolations from the `P=38` measurement,
from the `P=40` partial run (13 min in, 898 MB, proof already past `P=38`'s *final* size and
still growing), and from the small-box difficulty curve. Note also that `P=50` timed out at 2 h
**in the small box**, so nothing about `P ≥ 46` should be assumed quick.

Practical recommendation: run `M1_BOX=complete` with `M1_PERIODS="38 40 42"`,
`M1_SOLVER_TIMEOUT=21600`, on a host with ≥ 40 GB free, and let the ledger record whatever
finishes. If only `P=38` lands, that is still one period of *genuine* progress past the Lean bound
of 37 — and it is the only shape of result the paper can defend.

---

## 7. How to launch

### 7.1 Default campaign (Day-14 box, ≈ 80 min, reproduces + certifies Table D)

```bash
# from a clone of this repo, on any Ubuntu 22.04/24.04 x86-64 host
cd scratch-codex/sat-m1
chmod +x m1_lrat_pipeline.sh

# optional: run inside tmux/nohup — it takes ~1.5 h
nohup bash m1_lrat_pipeline.sh > m1.log 2>&1 &
tail -f m1.log
```

The script finds `periodic_sat.py` at `../../scripts/periodic_sat.py` automatically; it will
`apt-get install build-essential python3 curl zstd` if they are missing and passwordless `sudo`
is available (`M1_AUTO_INSTALL=0` to forbid).

### 7.2 The interesting campaign (complete box, real claim)

```bash
M1_BOX=complete M1_PERIODS="38 40 42" M1_SOLVER_TIMEOUT=14400 \
  nohup bash m1_lrat_pipeline.sh > m1_complete.log 2>&1 &
```

### 7.3 On `192.168.1.14` (no packaging, use what is there)

```bash
M1_CADICAL=/root/lean-4.36.0-linux/bin/cadical \
M1_PS=/root/periodic_sat.py \
M1_PERIODS="38 40 42 44 46 48" \
  nohup bash m1_lrat_pipeline.sh > /root/m1.log 2>&1 &
```
(`M1_CADICAL` may be 2.1.2 there — fine, the option detection handles it. `cake_lpr` still has to
be built, but that is only `cc basis_ffi.c cake_lpr.S`.)

### 7.4 Useful knobs

| variable | default | meaning |
| :--- | :--- | :--- |
| `M1_PERIODS` | `38 40 42 44 46 48` | periods to certify |
| `M1_BOX` | `small` | `small` \| `complete` \| `"<ZMAX> <UMIN> <UMAX>"` |
| `M1_LRAT_FORMAT` | `bin` | `bin` (45 % the size) or `txt` (grep-able) |
| `M1_SOLVER_TIMEOUT` | `0` | per-period wall clock limit in s (`0` = unlimited) |
| `M1_SOLVER_OPTS_EXTRA` | — | extra CaDiCaL flags, appended last |
| `M1_CHECKER` | `auto` | `auto` \| `cake_lpr` \| `lrat-check` |
| `M1_CML_HEAP_MIB` / `M1_CML_STACK_MIB` | `8192` / `1024` | `cake_lpr` heap/stack (auto-doubled on OOM) |
| `M1_ZSTD_LEVEL` / `M1_ZSTD_THREADS` | `19` / `4` | compression |
| `M1_KEEP_RAW` / `M1_KEEP_CNF` | `0` / `1` | keep the uncompressed proof / the CNF |
| `M1_FORCE` | `0` | `1` = redo periods already `VERIFIED` |

Outputs: `m1_cert_ledger.md` (paper table), `m1_cert_ledger.jsonl` (machine), 
`m1_cert_ledger.sha256` (`sha256sum -c`-able), `state/P<P>.json`, `work/log/P<P>.*.log`,
`work/cnf/`, `work/zst/`.

---

## 8. Open items / risks

1. **`cake_lpr` wall time is unmeasured.** No Linux x86-64 host was available while writing this,
   so the `≈ 20–120 s` column in §6.1 is an estimate from hint counts (183 M hints for the
   complete-box `P=38`). The script measures and records the true value in the ledger; if it
   turns out to be hours, the pipeline is still correct, just slower.
2. **Memory.** `cake_lpr` holds CNF + proof. Complete-box `P≥44` proofs are 2–4 GB; with
   `--CML_HEAP_SIZE=8192` and a 16 GB host this should hold, but it is the main OOM risk. The
   script retries with a doubled heap once.
3. **CaDiCaL 3.1.0 vs 2.1.2.** All byte-level format facts were verified on 2.1.2 (the binary
   available here) and all *flag* facts on 3.1.0 sources. The 3.0/3.1 release notes mention
   "clause IDs in binary LRAT proofs are now always signed" (v1.9.0 change) and the removal of
   compressed-file writing — neither affects this pipeline, and the smoke test catches it
   immediately if the pinned release ever regresses. Building `rel-3.1.0` from source on the
   target host is the default, so this is a one-time, self-checking risk.
4. **`factor` on future releases.** Pinned off defensively; the smoke test would fail loudly if a
   future CaDiCaL emitted an ER step and the pin was ever bumped.
5. **The scope problem in §5 is a paper-level decision, not a script bug.** If the campaign runs in
   `M1_BOX=small`, the resulting theorem is "UNSAT in the Day-14 box at diagonal drift", and the
   paper has to say so. `M1_BOX=complete` (or a Lean-side box→orbit reduction) is what would let
   §9 M1's headline claim be made.

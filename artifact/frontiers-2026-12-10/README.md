# Langton's Ant Formalization Frontiers — Timestamped Release `v0.3.0-2026-12-10`

This artifact snapshots **13 pure-kernel Lean 4 modules** (7,351 lines, **451
`theorem`/`lemma` declarations**, **201 of them axiom-free**) delivered in
research rounds 34–35 (2026-12-10), across the five orthogonal fronts, together
with the compiler logs of the **Lead's own** gate compile of every one of them.

Every module here was accepted by the campaign Lead by compiling *the frozen
bytes* under `-M1536 -DwarningAsError=true` and reading the `#print axioms` rows,
not by trusting a lane's report. The `.lean.log` beside each module is that
compile's stdout, byte-identical to the log archived at acceptance time.

## The headline: Front A's cut-free counting problem is solved, and its `C < 2` obligation is refuted

For `n = 5` under the uniform transport `a296_toBlock`
(interleave even/odd columns into one row, replicate the row four times), the
number `|cutFree 5 L|` of cut-free words of length `L` is now **determined for
every `L ≥ 4`**, and the campaign's longest-standing Front-A open statement is a
**theorem with a negative truth value**:

| module | statement (kernel, all `L`) |
| :--- | :--- |
| `A304CutFreeClosedFormEight` | `8 ≤ L → |cutFreeList 5 (L+1)| = 2·|cutFreeList 5 L|`, hence `|cutFreeList 5 L| = 43·2^(L−6)` for all `L ≥ 8` |
| `A305CutFreeEqualityRegion` | `4 ≤ L ≤ 7 → 4·|cutFreeList 5 L| = 3·2^L`, and **not** for any `L ≥ 8` |
| `A304bCutFreeTransferMatrix` | the mechanism: cut-freeness is a **prefix condition on the first 8 bits**, so `|cutFree L| = 172·2^(L−8)` is cylinder counting, and the `3/4` region is the width-deficiency regime |
| `A306RefuteCutFreeCountingObligation` | **`¬ a296_cutFreeCountingObligation`**: no rational rate `C = a/b < 2` bounds `|cutFree 5 L|·b^L ≤ a^L` for all `L`. Threshold is exactly `43/64` |
| `A307CutFreeWindowWidthSharp` | the 8-bit window is **sharp**: 7 bits provably do not suffice (explicit word pair), 8 bits do, for every length |

The two regimes join at `L = 8` for one structural reason: the only live match
checks are `k = 2` and `k = 4`, each reading a half-width-`≤ 4` prefix, and both
halves reach length 4 exactly at `L = 8`.

**`A306` in one line:** from `|cutFree 5 L| = 172·2^(L−8)` and any `a < 2b`, the
explicit witness `L = max 8 (2b)` gives `172·2^(L−8)·b^L > a^L` by a pure `Nat`
binomial step (`(d+1)^L ≥ d^L + L·d^(L−1)`), with `43·L > 21·d`. `A306` also
proves the sharpness side: at `C = 2` the bound **never** breaks, because it is
exactly `172 ≤ 256`.

## The rest of the snapshot

- `persist-b/` — **Front B**: `S112` completes the `candidateGeom` criterion on
  the `P % 4 = 0` residue (`candidateGeom ⟺ even popcount ∧ drift ≠ 0`) and
  **refutes** "even popcount suffices" at that residue with a 0-axiom kernel
  witness, inhabited on both sides. `S113` closes a round-31 micro-gap: the
  layer table `(P, c) ↦ dirOf (P + 2c)` has minimal period **4 in `P`** and
  **2 in `c`**, both now with their own kernel rows.
- `persist-bprime/` — **Front B′ (retired)**: `BP148` gives the exact law for
  the retired port quantity's fibres, `voltageFiber N (N−2p) = C(N,p)`, by a
  first-bit Pascal induction. A signal whose law is a binomial coefficient on
  the prefix popcount cannot be a monotone-immune event; this **strengthens the
  retirement** and revives nothing.
- `persist-c/` — **Front C**: `Round144` proves `rUsedUpTo` is **monotone in the
  horizon for every state** (kernel, not a finite check), which retroactively
  sharpens round 143's negative — the missing ingredient is a *strict-increase
  density* statement, not monotonicity. `Round145` makes that missing ingredient
  an **equivalence**: a step strictly increases the rank-used count **iff** it
  opens a new undirected edge landing on an already-visited cell.
- `persist-d/` — **Front D**: `CaseI98` (family 19 band-1 prefix, 12 clauses, no
  published family-19 clause is empty at `t = 4`), `CaseI99` (the first **q = 9
  clause table**, 88 mechanically extrapolated clauses, all inhabited at
  `t ∈ {4,5}`, with the two `t = 4`-empty clauses proved empty by `omega`), and
  `CaseI100` (**family 20**, `c = 12`, `(12t−1, 11t−1)`, `q = 10`, 12 single-step
  class lemmas). **No family is proved** — see the limits below.

## Trust boundaries

- **Pure kernel (`[K]`).** Every module compiled under Lean 4 with
  `-M1536 -DwarningAsError=true`, **0 errors, 0 warnings, 0 memory-cap hits**.
  Across all 13: **0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`,
  0 custom `axiom`, 0 `private theorem`, 0 `native_decide`, 0 `def … : Prop := True`.**
  Every axiom set observed is a subset of `{propext, Quot.sound, Classical.choice}`;
  `Classical.choice` appears only in `CaseI100` (22 rows, via `omega` over `Int`)
  and is listed row by row in its log. **201 of 451 theorems carry no axioms at all.**
- **Tier discipline.** Nothing in this snapshot is BFS-derived. Where a lane's
  number came from an external computation rather than the kernel, the file says
  so in its own header (e.g. `CaseI99` labels `cap99 = 31t − 3 + m` as
  BFS-derived evidence and its table as a candidate, **not** BFS-cross-checked).

## What this snapshot does NOT license

1. **No ant-trajectory conclusion of any kind.** No highway statement, no period
   statement about `run s n`, nothing about `(run s n).pos` or `.dir`. The
   combinatorics here is over word→block transports and closed-block clause
   tables.
2. **Front A is `n = 5` only.** `|cutFree 5 L|`'s closed form, the `3/4` region,
   the 8-bit window and its sharpness are statements about
   `a296_cutFreeBelowDec 5`. Nothing here says anything about `n ≠ 5`, and the
   richer word→block map is untouched. `C < 2` is refuted **for the uniform
   transport at `n = 5`**; a different transport could still admit a sub-2 rate.
3. **No two-sided subshift / SFT claim.** The forbidden patterns are anchored at
   bit 0 and `take 8` is a *prefix* window of a *finite* word. `A304b`'s honest
   limit note is kept: the object is a prefix code of width 8, not a general SFT.
4. **No family is proved, in any version of this ledger.** Families 16, 17, 18,
   19 and 20 all remain **open**; `CaseI98`/`CaseI99`/`CaseI100` deliver prefix
   fragments and counts, never completeness. `CaseI99`'s `min_t = 5` is a kernel
   fact **about a mechanically extrapolated table**, whose two forcing clauses
   live in the two bands no independent layer has checked.
5. **Front B′ stays retired.** `BP148` quantifies the retirement; it does not
   revive it. No `o(N)`, no sublinear, no midpoint claim.
6. **Front C's asymptotics stay open.** `blank`'s rank unboundedness
   (`∀ k, ∃ N, k ≤ rUsedUpTo blank N`) is a bare `Prop`, never asserted and never
   refuted; only `k ≤ 8` is proved, and that ceiling is self-imposed.
7. **The general finite-initial-state Highway Conjecture remains open.**

## Reproducing

The modules import earlier accepted modules from the same repository (for
`A306`: `A304` → `A297` → `A296` → …). To re-check any of them:

```
export LEAN_PATH="<repo>/.lake/build/lib/lean:<repo>/artifact/frontiers-2026-12-10/persist-a-width:\
<repo>/artifact/frontiers-2026-12-10/persist-b:<repo>/artifact/frontiers-2026-12-10/persist-bprime:\
<repo>/artifact/frontiers-2026-12-10/persist-c:<repo>/artifact/frontiers-2026-12-10/persist-d:<repo>/scratch-codex/persist-a-width:\
<repo>/scratch-codex/persist-b:<repo>/scratch-codex/persist-bprime:<repo>/scratch-codex/persist-c:\
<repo>/scratch-codex/persist-d:<repo>/scratch-codex/audit-v21/build"
cd <repo>/artifact/frontiers-2026-12-10
/usr/local/bin/lean -M1536 -DwarningAsError=true persist-a-width/A306RefuteCutFreeCountingObligation.lean
```

`SHA256SUMS.txt` is the cryptographic manifest of every file in this release,
including the 13 gate logs.

**Re-verified from *this* artifact, not from the pre-release tree:** on release
day the Lead re-compiled five of the thirteen copies (`A306` 8 rows, `A307` 43,
`S113` 7, `Round145` 19, `CaseI100` 42) directly out of
`artifact/frontiers-2026-12-10/`, each `EXIT=0` with the axiom-row count
unchanged. That check is the reason this README's recipe is printed rather than
assumed: an artifact whose sources do not recompile is a tarball, not a release.

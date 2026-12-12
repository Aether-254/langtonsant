# ROUND 26 — Lane P6 (Front C: rank-1 envelope, unconditional vs. dichotomy)

## Deliverables

| item | value |
| :--- | :--- |
| file | `scratch-codex/persist-c/Round136RankOneUnconditional.lean` |
| lines | 346 |
| md5 (before == after, source unmodified by build) | `f54082e734746f12f5a6934f3b6d5aec` |
| compile | `EXIT=0` |
| wall | `1 s` |
| printed / total | `12 / 12` |
| axiom set | `{propext, Classical.choice, Quot.sound}` |
| axiom-free theorems (`#print axioms = []`) | 3 (`r136_rank_zero_witness`, `r136_rank_one_witness`, `r136_envelope_nonvacuous`) |
| open `def : Prop` markers | 2 |

Compile command (exactly as briefed):

```bash
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
cd /root/langtonsant/scratch-codex/persist-c && /usr/local/bin/lean -M1536 -DwarningAsError=true -o Round136RankOneUnconditional.olean Round136RankOneUnconditional.lean
```

Full `#print axioms` audit (12 theorems):

```
r136_rank_zero_envelope                        [propext, Classical.choice, Quot.sound]
r136_rank_one_envelope_of_revisit_le_one       [propext, Classical.choice, Quot.sound]
r136_rank_one_envelope_of_small_horizon        [propext, Classical.choice, Quot.sound]
r136_rank_one_envelope_of_two_regimes          [propext, Classical.choice, Quot.sound]
r136_rank_one_dichotomy_implies_regimes        [propext, Quot.sound]
r136_rank_one_envelope_dichotomy               [propext, Classical.choice, Quot.sound]
r136_rank_one_counterexample_obstruction       [propext, Classical.choice, Quot.sound]
r136_rank_one_envelope_of_global_revisit_le_one[propext, Classical.choice, Quot.sound]
r136_rank_zero_witness                         []  (kernel decide)
r136_rank_one_witness                          []  (kernel decide)
r136_envelope_nonvacuous                       []  (kernel decide)
r136_rank_one_master                           [propext, Classical.choice, Quot.sound]
```

Forbidden-token scan: no `sorry`, `axiom`, `opaque`, `native_decide`,
`implemented_by`, `unsafe`, `Lean.ofReduceBool` (only documentation mentions).

## What the file proves (12 theorems)

1. **`r136_rank_zero_envelope`** — rank-0 slice is unconditional: `rUsedUpTo ≤ 0 → undMult ≤ 1`.
2. **`r136_rank_one_envelope_of_revisit_le_one`** — rank-independent: `revisitCount ≤ 1 → undMult ≤ 2`.
3. **`r136_rank_one_envelope_of_small_horizon`** — rank-independent: `N ≤ 7 → undMult ≤ 2`.
4. **`r136_rank_one_envelope_of_two_regimes`** — union of (2)+(3).
5. **`r136_rank_one_dichotomy_implies_regimes`** — under `rUsedUpTo ≤ 1`, the
   Round-93 dichotomy `revisitCount ≤ rUsedUpTo ∨ N ≤ 4·rUsedUpTo+3` **collapses**
   to `revisitCount ≤ 1 ∨ N ≤ 7`.
6. **`r136_rank_one_envelope_dichotomy`** — the rank-1 envelope under the
   Round-93 dichotomy (re-derivation of Round 135's `r135_rank_one_envelope`
   through the collapse).
7. **`r136_rank_one_counterexample_obstruction`** — any hypothetical
   counterexample to the *unconditional* rank-1 envelope must satisfy
   `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 8 ≤ N`.
8. **`r136_rank_one_envelope_of_global_revisit_le_one`** — the exact reduction:
   `(∀ s N, rUsedUpTo = 1 → revisitCount ≤ 1)` ⟹ unconditional rank-1 envelope.
9. **`r136_rank_zero_witness`** — `blank`, `N = 3`: rank 0, `undMult = 1`
   (attains the bound).
10. **`r136_rank_one_witness`** — `twoBlack`, `N = 12`: rank 1, `undMult = 2`
    (attains the bound).
11. **`r136_envelope_nonvacuous`** — both bounds are attained.
12. **`r136_rank_one_master`** — bundled synthesis of 1–11.

## Verdict on the brief's two alternatives (both honest)

The brief asked: remove the Round-93 dichotomy for `r ≤ 1`, **or** prove the
dichotomy is necessary by exhibiting `rUsedUpTo ≤ 1 ∧ undMult > 2`.

- **Neither alternative is closed here, and the reason is now pinned exactly.**
- The unconditional rank-1 envelope is **open** (`r136_rank_one_envelope_unconditional_open`),
  but theorem 8 reduces it to the cleaner statement
  `r136_unicyclic_revisit_le_one_open : ∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1`
  ("a unicyclic window performs at most one edge revisit").
- No counterexample exists in the searches below, so the dichotomy is **not**
  currently provable to be necessary; the dichotomy is only the *known*
  sufficient condition, not a necessary one.

### Empirical search (Python, exact Lean semantics: `qUsed`, `revisitCount`, `undMult`)

| search | scope | result |
| :--- | :--- | :--- |
| exhaustive 3×3 | all 512 black-subsets × 9 starts × 4 dirs = 18 432 trajectories, `N ≤ 150` | max `undMult` at rank ≤ 1 is **2**; never a unicyclic window with `revisitCount ≥ 2` |
| random patches | 300 000 configs, sides 4–8, `N ≤ 400` | same: max `undMult = 2`; no `revisitCount ≥ 2` at rank 1 |
| random patches | 100 000 configs, sides 4–12, `N ≤ 500` | same: max `undMult = 2`; longest rank-1 phase 34 steps, still `undMult = 2` |

Conclusion of the census: at `rUsedUpTo = 1` the ant never (in the search
space) makes more than one edge revisit, hence `undMult ≤ 2` via theorem 2.
This is the *reduced open statement*, not a proof.

## Item 4 — cross-lemma with Front A width bounds (A291 / A293)

**Not composable.** `A291WidthEightTenUniversal` / `A293WidthTenCutClassification`
formalise the *closed-block* width ladder (`Width`, `MatchAt`, `SpinCompatible`,
`CutAtM`, `HalfWidth`, `signCharge`), a static classification of periodic
highway blocks. Front C's rank hypothesis is about the *trajectory* window
(`rUsedUpTo = qUsed`, `revisitCount`, `undMult = mult(u,v)+mult(v,u)`). There is
**no shared vocabulary** between the two systems; the only object that would
join them is the (open) highway conjecture, so no non-trivial cross-lemma can
be stated without assuming it. Nothing false was asserted; the report records
the non-composability instead.

## Open list & missing inputs

- `r136_rank_one_envelope_unconditional_open` — the unconditional rank-1 envelope
  (`rUsedUpTo ≤ 1 → undMult ≤ 2`), horizon-free.
- `r136_unicyclic_revisit_le_one_open` — the reduced form
  (`rUsedUpTo = 1 → revisitCount ≤ 1`), which theorem 8 shows implies the former.

Missing input to close Front C at rank 1: a kernel proof of the unicyclic
revisit bound, or a concrete `(s, N, u, v)` with `rUsedUpTo ≤ 1 ∧ undMult > 2`
(which the censuses did not produce). The dynamic obstruction (an ant cannot
complete a second lap of the closing cycle because every cycle cell has been
colour-flipped once) is the natural route, but no lemma of that shape is in the
imported chain; the theta-frame analogue lives in Round 67/70.

GATE: EXIT=0 prints=12/12 axiomfree=3 open=2

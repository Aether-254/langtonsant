# ERRATA for the `v0.3.0-2026-12-10` snapshot

**Additive file.** The tagged tree (`32874e2`, tag `v0.3.0-2026-12-10`) is **not**
edited, and the `README.md` in this directory is frozen as published. This file
is added afterwards, on the branch, so that a reader who finds the snapshot
after the fact is not left with a claim the campaign has since corrected.

Written by the Lead at 2026-12-10 15:0x (+08:00), round 36, after an independent
`Σ`/source audit by F10 (`research/PREPRINT_V11_DELTA_V8.md` §5.3, §ERRATA).

---

## E1 — "the campaign's longest-standing Front-A open statement" (`README.md:18`) — framing error

The README says the `C < 2` obligation was "the campaign's longest-standing
Front-A open statement". As **literally written**, the obligation was never
plausible, and the campaign's own census (round-35 F9) showed it:

the obligation is `∃ a b, b > 0 ∧ a < 2b ∧ ∀ n L, |cutFree n L| · b^L ≤ a^L`.
Instantiate at `(n, L) = (5, 1)`. The transport checks only `k ∈ {1,2,3,4}`
(`List.range 5` with the `if 1 ≤ k` guard, `A296CutFreeSurvivorType.lean:131`),
odd `k` can never match (`A307`), and at `L = 1` the halves have lengths `1`
and `0`, so `k = 2` and `k = 4` both die on the width conjunct. Every one-bit
word is cut-free: `|cutFree 5 1| = 2`. The obligation then reads `2b ≤ a`,
contradicting its own hypothesis `a < 2b`.

So the honest framing is the **pair**, and this is what the snapshot proves:

| refutation | scope | what it licenses |
| :--- | :--- | :--- |
| `L = 1` instantiation | none — kills the statement by instantiation | nothing asymptotic; **not** in the snapshot as a theorem (it was an `[E]` measurement + Lead prose at tagging time) |
| `A306RefuteCutFreeCountingObligation` | `L = max 8 (2b)` only, i.e. **tail-only** | every rate `C < 2` is killed using only `L ≥ 8`, where the ratio is `(43/64)·(2b/a)^L`; this is the statement the `43/64` **threshold** is about, and it survives if small `L` is excluded |

`A306` is correct and tight at `C = 2`; it is simply **not minimal**. The
mutable GitHub Release body for `v0.3.0-2026-12-10` was amended in round 35 with
a "Post-publication sharpening" section saying exactly this. The immutable
snapshot keeps the claim it actually proves.

## E2 — `CaseI100Family20Prefix.lean`: `caseI100_clause_count` does not measure what its docstring says

`pred100_clause_count` (`:321`) and `caseI100_clause_count` (`:330`) have
**byte-identical statements** (`eastClauseCount100 + … + southClauseCount100 = 12`);
`diff` of the two declarations is `1c1` — the theorem name only. The second
docstring says it counts "the number of `case100_*` single-step class lemmas
proved in this file", but it counts the four clause lists, not the twelve
lemmas. Both proofs are valid and both numbers are 12, so **no theorem is
false**; the label overstates what is measured, and it is the same class of
defect as `ci99_t4_empty_count := 2` (a bare literal standing where a derived
count belongs). Round-36 F10 found it; the fix belongs in a new module, not in
an accepted file.

## E3 — tooling note: round-35 archive summary filenames are not uniform

Four modules wrote `<Module>.lean.summary` and three wrote `<Module>.summary`
in `research/gate-logs-2026-12-10-round35/`. A checker keyed on a single
spelling reports three **phantom** `MISSING_LOG` entries. This is a defect in
the archive convention, not in any round-35 verdict; round-36's `--archive-check`
must accept both spellings and say so.

## E4 — a note on what this file is not

It is not a re-gate. Every verdict in the snapshot stands: 13 modules, 451
`theorem`/`lemma` declarations, 201 axiom-free, all compiled from the frozen
bytes by the Lead, all logs archived. Nothing here changes a kernel fact.

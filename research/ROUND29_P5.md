# ROUND 29 — Lane P5 — A296CutFreeSurvivorType

- File: `scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean`
- MD5: `356e00e71652c7ccdeda48055456dcdb` (stable before/after gate)
- Exact command:

```
LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:\
/root/langtonsant/scratch-codex/audit-v21/build:\
/root/langtonsant/scratch-codex/persist-a-width:\
/root/langtonsant/scratch-codex/persist-b:\
/root/langtonsant/scratch-codex/persist-bprime:\
/root/langtonsant/scratch-codex/persist-c:\
/root/langtonsant/scratch-codex/persist-d" \
/usr/local/bin/lean -M1536 -DwarningAsError=true \
  scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean
```

- `EXIT=0`, `errors=0`, `warnings=0`, `memcap=0`, `SORRYAX_IN_LOG=0`
- Gate script verdict: `GATE_VERDICT=PASS`, `printed=17/17`, `defs_prop=1/1`, `UNPRINTED=0`
- Wall: `18.8s`

## What was built (A295's gap)

1. Finite word type `a296_Word L := Vector Bool L` (Mathlib is absent, so
   `Fintype`/`Finset` do not exist; the exhaustive nodup enumeration
   `a296_allWords` is the `Fintype`-free cardinality proxy, and
   `a296_cutFreeList n L` is the `Finset`-free cut-free subset proxy).
2. `a296_card_words : (a296_allWords L).length = 2^L` — the lemma A295 lacked.
3. `a296_cutFreeList` + membership lemma
   `a296_mem_cutFreeList : w ∈ a296_cutFreeList n L ↔ A295.CutFreeBelow n (a296_toBlock w)`.
4. Exact instance by chunked kernel evaluation (`decide`), chunks of 256 words
   (each chunk under `-M1536`; a single 512-word `decide` OOMs, so the split is
   4 × 2^8 words with `List.countP` + `List.countP_map`).
5. Nonempty and proper-subset witnesses (explicit words, both directions).
6. The general law stays an UNPROVED OBLIGATION `def : Prop` (never a theorem).

## Transport (documented in the file header)

`a296_toBlock w = (r, r, r, r)` with `r = ⟨ev, od⟩`, `ev = c₀c₂c₄…`,
`od = c₁c₃c₅…` (interleaved, uniform block).  Under this transport
`CutFreeBelow 5` depends only on the first 8 bits, so the cut-free density is a
constant fraction of `2^L`.

## Measured instance

- `(n, L, cardinality, C) = (5, 10, 688, 2)`.
- `a296_card_cutFree_5_10 : (a296_cutFreeList 5 10).length = 688`
- `a296_cutFree_5_10_bound : … ≤ 2^10` (i.e. `C = ceil(688^(1/10)) = 2`)
- `a296_cutFree_5_10_lt : … < 2^10` (proper subset)
- `a296_cutFree_5_10_nonempty : 0 < …`
- Measured sub-counts: `L = 8` → `172` per tail extension (4 extensions), and
  `L = 10` → `4 × 172 = 688`.  External probe agrees: `L = 6 → 43`,
  `L = 8 → 172`, `L = 10 → 688`, i.e. `43 · 2^(L-6)` for even `L ≥ 6`.

## Honest ceiling

`C = 2` here is the trivial `C = 2` instance (the cut-free subset is exactly
`688 = 43·16` of `1024 = 2^10` words).  The measured density is `43/64 ≈ 0.672`,
a positive fraction, so under this uniform transport the per-word growth rate is
exactly 2 — the general `C < 2` bound is NOT proved, and for this transport it is
in fact false; a `C < 2` law requires a richer word→block transport or a
counting/entropy argument.

## What is NOT proved (kept as `def : Prop`)

`a296_cutFreeCountingObligation` (rational-rate form, no `Real` needed):
`∃ a b, b > 0 ∧ a < 2*b ∧ ∀ n L, (a296_cutFreeList n L).length * b^L ≤ a^L`.

## Axiom profile (every declaration printed)

- `[propext]` only: `a296_cutFreeList_length_eq_countP`, `a296_chunk_*_count` ×4,
  `a296_card_cutFree_5_10`, `a296_cutFree_5_10_bound`, `a296_cutFree_5_10_lt`,
  `a296_cutFree_5_10_nonempty`, `a296_cutFreeCountingObligation`.
- `[propext, Quot.sound]`: `a296_card_words`, `a296_allWords_complete`,
  `a296_nodup_map_push`, `a296_allWords_nodup`, `a296_cutFreeBelowDec_iff`,
  `a296_mem_cutFreeList`, `a296_cutFree_5_10_exists`, `a296_cutFree_5_10_omits`.
- No `sorry`, no `sorryAx`, no `axiom`, no `native_decide`, no
  `Lean.ofReduceBool`, no `opaque`, no `unsafe`, no `implemented_by`.
- No `private theorem`; the obligation is a `def : Prop` and is not counted as a
  theorem (`printed=17/17`).

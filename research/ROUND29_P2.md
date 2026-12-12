# Round 29, Lane P2 — S101 Survivor-Count Stratification (kernel fact)

Deliverable: `scratch-codex/persist-b/S101SurvivorCountStratification.lean`
md5: `cf9de8db3dee4d9c566e0e3bcb027a11`

## Hard-gate result

```
cd /root/langtonsant && LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-b/S101SurvivorCountStratification.lean
```

- EXIT = 0, 0 errors, 0 warnings.
- Peak RSS = 1,079,252 KB ≈ 1054 MB ≈ 1.03 GiB (cap -M1536 = 1536 MiB).
- Wall ≈ 22.9 s (import is ~0.65 s; the rest is the 61 per-chunk `decide` histograms).
- printed/total = 72/72 (every public theorem has a `#print axioms` row).

## What was delivered

1. `s101_popCount : Nat → Nat` — popcount in bits 0..23 (`(List.range 24).countP (fun i => n.testBit i)`);
   exact Hamming weight on the whole `P = 24` mask vocabulary (all masks `< 2^24`).
   Lemmas: `s101_popCount_zero`, `s101_popCount_lt` (`< 25`), `s101_popCount_pow2_sub_one`
   (for `k ≤ 24`, `s101_popCount (2^k - 1) = k`), plus helper `s101_countP_range_lt`.
2. Exact stratum counts: `s101_stratum_c0 .. s101_stratum_c60` (61 chunk histograms, closed
   numerals by `decide`) + `s101_stratum_total` assembled by binwise addition (same `++`-append
   pattern as S93's `List.all_append`).
   Full histogram (bin = popcount):
   `[0,0,0,0,25,0,116,0,341,0,531,0,307,0,106,0,14,0,4,0,0,0,0,0,0]` (sum = 1444).
3. Structural lemma `s101_stratification_refuted`: `∃ a b, s101_popCount a = s101_popCount b ∧
   S87.prunePrefix 24 12 (maskWord a) ≠ S87.prunePrefix 24 12 (maskWord b)`,
   witness `a = 0x2842` (survivor), `b = 0xf` (non-survivor), both popcount 4, by `decide +kernel`.
   Popcount stratifies but does NOT identify.
4. Non-vacuity: `s101_minPopCountSurvivor = 0x2842` (popcount 4), `s101_maxPopCountSurvivor =
   0xe75f6f` (popcount 18), both `prunePrefix 24 12 = true`; `s101_nonempty_strata_count`:
   exactly 8 nonempty strata `{4,6,8,10,12,14,16,18}`.

## Axiom profile (per-theorem rows, 72/72 printed)

- `[propext]` (66): `s101_popCount_zero`, `s101_stratumCount_append`,
  `s101_stratum_c0..c60` (61), `s101_stratification_refuted`,
  `s101_minPopCount_survivor`, `s101_maxPopCount_survivor`.
- `[propext, Quot.sound]` (5): `s101_popCount_lt`, `s101_countP_range_lt`,
  `s101_hist_append`, `s101_stratum_total`, `s101_nonempty_strata_count`.
- `[propext, Classical.choice, Quot.sound]` (1): `s101_popCount_pow2_sub_one`.

All within the campaign trust base `⊆ {propext, Classical.choice, Quot.sound}`.
Zero `sorry`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `opaque`, `unsafe`,
`implemented_by`, `private theorem`, or `def : Prop` obligation.

## NOT done (honest ceiling)

This file counts and stratifies the *already materialised* `S93.survivors24` list. It does
**not** prove `S87.survivorComplete 24 12 S93.survivors24` (the `2^24 = 16777216`-word
enumeration), so `S93.s93_no_consistent_word_24` and the headline
`¬ ConsistentWord 24 w` remain OPEN. The stratification is a genuine coarsening, not a
completeness shortcut: `s101_stratification_refuted` shows equal popcount does not force
equal `prunePrefix`, and no enumeration is discharged here.

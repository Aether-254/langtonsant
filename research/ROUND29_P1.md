# ROUND29 P1 — S100 FinalHeadingCountDetermined

Lane P1 deliverable: `scratch-codex/persist-b/S100FinalHeadingCountDetermined.lean`.

## Result

The final heading of `wordTrace w P` is a function of the true-bit count alone:
`(wordTrace w P).2 = s100_dirOf (P + 2 * s100_countTrue w P)` with
`s100_dirOf n = (.right)^[n] .north`.  Consequently the heading conjunct of
`candidateGeom` is count-determined while drift/phase stay positional.

## Per-theorem statement + axiom row (printed/total = 19/19)

1. `s100_iter_succ` — `s100_iter f (n+1) x = f (s100_iter f n x)` — `[]`
2. `s100_iter_add` — `s100_iter f (a+b) x = s100_iter f b (s100_iter f a x)` — `[]`
3. `s100_right3_eq_left` — `.right^[3] d = d.left` — `[]`
4. `s100_turn_comm` — `turn b (turn b' d) = turn b' (turn b d)` — `[]`
5. `s100_dirOf_step_false` — `turn false (s100_dirOf n) = s100_dirOf (n+1)` — `[]`
6. `s100_dirOf_step_true` — `turn true (s100_dirOf n) = s100_dirOf (n+3)` — `[]`
7. `s100_wordTrace_snd_eq_dirOf` — heading normal form — `[propext, Quot.sound]`
8. `s100_wordTrace_snd_count` — equal counts → equal headings — `[propext, Quot.sound]`
9. `s100_candidateGeom_eq_heading_and_rest` — `&&`-split of `candidateGeom` — `[]`
10. `s100_prunePrefix_eq_heading_and_rest` — `&&`-split of `prunePrefix` — `[]`
11. `s100_headingConj_congr_count` — heading conjunct count-determined — `[propext, Quot.sound]`
12. `s100_candidateGeom_congr_count_drift` — count+drift → candidateGeom agrees — `[propext, Quot.sound]`
13. `s100_prunePrefix_congr_positional` — drift/phase positional — `[propext, Quot.sound]`
14. `s100_eval_std_count` — `s100_countTrue stdHighwaySE 104 = 46` — `[propext, Classical.choice, Quot.sound]`
15. `s100_eval_std_heading` — `(wordTrace stdHighwaySE 104).2 = .north` — `[propext, Classical.choice, Quot.sound]`
16. `s100_eval_masked_count_2842` — `s100_countTrue (maskWord 0x2842) 24 = 4` — `[propext]`
17. `s100_eval_masked_heading_2842` — `(wordTrace (maskWord 0x2842) 24).2 = .north` — `[propext]`
18. `s100_eval_same_count_same_heading` — ∃ distinct words, equal count, equal heading — `[propext]`
19. `s100_eval_diff_count_diff_heading` — ∃ words, distinct counts, distinct headings — `[propext]`

`Classical.choice` on rows 14–15 is inherited transitively from the upstream
literal `LangtonsAnt.highwayWord` (inside `TwoCellDiagonal.stdHighwaySE`), the
same as the tree's own `S55.stdHighwaySE_nonvacuous`; it is not introduced by
any proof step of this file.

## What is NOT proved

- The `2^24` enumeration `survivorComplete 24 12 survivors24` remains OPEN.
  The count lemma collapses the *heading* conjunct to a weight-class test (a
  popcount + mod-4 check; parity of `c` for even `P`), but the drift and
  colour-law phase conjuncts stay positional, so the search is still `2^24`.
- The `sum_k C(P,k) * (positional cases at k)` regrouping is a tautological
  partition, NOT a saving, and is NOT stated as a theorem here.

## Exact command (hard gate (a))

```
cd /root/langtonsant && LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-b/S100FinalHeadingCountDetermined.lean
```

## Results

- EXIT = 0
- error lines = 0, warning lines = 0
- wall time ≈ 6.7 s
- md5 = `4cf0c1270fbe8dd0d05249976296bd69`

# Fam16 q=6 per-class step closures — CaseI88 handoff note (2026-12-09)

Front D, Fam16 (a,b)=(8t−1, 7t−1), q=6, r=t−1, t≥4.

## Deliverable

`scratch-codex/persist-d/CaseI88Fam16Q6PerClassStepClosures.lean` — **PARTIAL**,
per-class successor-table step closures of `pred88` (64 atomic classes).

Gate (exit 0, `-DwarningAsError=true`, 0 memory errors):
```
cd scratch-codex/persist-d
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
/usr/local/bin/lean -M1536 -DwarningAsError=true CaseI88Fam16Q6PerClassStepClosures.lean
```

## Closed (59 of 64)

All **east** (15), all **north** (17), all **west** (15), and **south** S_b0_A,
S_b0_r1..r6, S_b1_A, S_b1_r1..r4 (12).  Axiom audit (`#print axioms` on every
closed class + witnesses): only `propext`, `Classical.choice`, `Quot.sound`
(the standard pure-kernel baseline); **no `sorryAx`, no custom axioms**.

Non-vacuity (concrete numerals, `decide` only on closed numerals):
- WHITE: `(L=31, east)` → `(4, south)`, `phi88 4 31 = (0,-2)`, `phi88 4 4 = (0,-3)`.
- BLACK: `(L=31, east)` → `(58, north)`, `phi88 4 58 = (0,-1)`.

## Open (5 of 64) — proven correct in isolation, excluded by −M1536 ceiling

`case88_S_b1_r5`, `case88_S_b1_r6`, `case88_S_b2_A`, `case88_S_b2_eq`,
`case88_S_b2_r1`.

All five compile **exit 0** in isolation (prefix + just those 5, `-M1536`).  The
full 64-class single file also compiles **exit 0** under `-M3000`.  The 64-in-one
build exceeds the mandated `-M1536` heap: peak RSS for 59 classes is ~1.57 GB and
Lean's internal memory budget trips at the 60th class (S_b1_r5).  So the single
deliverable file caps at 59; the five are reported open here (proofs exist).

## Bugs found & fixed in the CaseI87 source (transferable lessons)

1. **Truncated `pred87` south arm**: the last south clause (band2 r1
   `k=2 ∧ t≤o ∧ o≤m+1+t ∧ (o+t)%2=0`) was missing from the extracted prefix;
   restored it (south has 17 clauses, not 16).
2. **"Last clause" `Or`-nesting**: several class bodies used `Or.inr^{n-1} (Or.inl e)`
   for the *rightmost* clause of a heading, which must be `Or.inr^{n-1} e` (no
   `Or.inl`).  Fixed in E_b2_r1 (north band3 B), E_b3_B (south band2 r1),
   N_b2_A (east band3 B), N_b3_B (west band2 A_mm1), S_b2_A (east band3 B).
3. **`1*t` vs bare `t`**: run-1 clauses need `m88+1+1*t` / `(+1*t)%2`; one class
   (W_b0_r1 white) used bare `t`.  Fixed.
4. **Band-3 B upper bound**: source `h2 : o ≤ t + m88 t` does not literally match
   `X88_r1`/`c88_r1`'s `o ≤ m88+1+1*t`; bridge with `(by omega)` in E_b3_B,
   N_b2_A, N_b3_B, S_b2_A.
5. **N_b1_tm1** source has no `h2`/`h3` (only `h1 : o = t−1`); `X88_r1lo`/`c88_r1lo`
   needed `(by omega) (by omega) (by omega)`.

Master `phi88_step`, `no_drift_of_depth_cap88`, `caseI88_q6_full_linear_excess`
remain **open** and are **not** claimed.

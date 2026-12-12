# Round 24 P7 — Case I Seventeenth-family prefix (q = 7)

Front D lane P7. Family: ladder rule `(a,b) = (c·t−1, (c−1)·t−1)`, c = n/2 + 1.
Family 17 ⇒ c = 9 ⇒ `(a,b) = (9t−1, 8t−1)`, q = 7, r = t−1, t ≥ 4.

## Family-ownership grep (run BEFORE writing)

```
grep -rn "9 *\* *t *- *1\|9t - 1\|SeventeenthFamily\|CaseI86" scratch-codex/
```

- `SeventeenthFamily`: no hits.
- `CaseI86`: exactly one hit —
  `scratch-codex/audit-v26/gate_round_2026_12_09_2200/RESULT_22.md:281: persist-d/CaseI86*.lean : NO SUCH FILE`.
- `9 * t - 1`: all hits are inside `CaseI67EighthFamilyExcess.lean` (the q=8 family,
  unrelated), not a lane claiming this family.

Conclusion: **no lane owns this family**; proceeded to own it.

## Deliverable

`scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean` (862 lines).
md5: `59fb402736f021d9a3833da35d51d264`.

Defined and proved: `a86`, `b86`, `m86`, `cap86 t = 25*t − 3 + m86 t`,
`k86` (bands 0..3), `o86`, `X86`/`c86`/`phi86` (staircase, X-coeff 8, c-coeff 9,
8 offset runs j = 0..7), `m86_nonneg`, `m86_le`, `m86_even`, `phi86_reduce`,
`k86_r0..r3`, `X86_low/c86_low/X86_r1..r5/c86_r1..r5`, `pred86` (12-clause
prefix table), `pred86_clause_count = 12` (by `decide`, COUNTING only), and the
12 per-class closures below.

Closed (each `cases c` + per-direction `omega`; `m86_even` held in context via
`heven` in every lemma, never `clear`ed):
`case86_E_b1_r1/r2/r3`, `case86_W_b1_r1/r2/r3`,
`case86_N_b1_r2/r3/r4`, `case86_S_b1_r2/r3/r4`.

Open (bare `def … : Prop`, NOT proved, family NOT claimed):
`caseI86_step_open`, `caseI86_no_drift_open`, `caseI86_q7_full_linear_excess_open`.

## Gate

```
cd /root/langtonsant/scratch-codex/persist-d
LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" \
  /usr/local/bin/lean -M1536 -DwarningAsError=true \
  -o CaseI86SeventeenthFamilyPrefix.olean CaseI86SeventeenthFamilyPrefix.lean
```

- EXIT = 0 (clean, 0 warnings, 0 memory errors).
- Wall ≈ 17.6 s (includes shared 2-slot flock wait).
- Prints (full `#print axioms` audit, 10 lines) — summary below.

## Axiom audit

All 35 declarations audited; every axiom ⊆ {propext, Classical.choice, Quot.sound}.
Axiom-free count = **3**: `pred86_clause_count`, `a86_spec`, `b86_spec`
(`#print axioms` → "does not depend on any axioms").
No `sorry`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `unsafe`,
`Lean.ofReduceBool`, no Mathlib (forbidden-token scan clean; only the docstring
mentions those words).

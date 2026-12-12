# ROUND 24 — lane F8 (Front D support): the 5 remaining `pred88` classes

Deliverable: `scratch-codex/persist-d/CaseI89Fam16RemainingClasses.lean` (634 lines, namespace
`LangtonsAnt.CaseI89`, imports `CaseI88Fam16Q6PerClassStepClosures` + `CaseI85SixteenthFamilyExtend`).
md5 lean `2c0340003b77ea962f3384860ddfe104`, olean `856d855e3261550251d8848f0d3414ac`.

## Gate (exact command, shared 2-slot flock)
```
cd /root/langtonsant/scratch-codex/persist-d
LEAN_PATH=/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d \
 /usr/local/bin/lean -M1536 -DwarningAsError=true -o CaseI89Fam16RemainingClasses.olean CaseI89Fam16RemainingClasses.lean
```
EXIT = 0, wall = 10.0 s, `#print axioms` lines = 35 (18 axiom-free; 17 ⊆ {propext, Classical.choice,
Quot.sound}). No `sorry`/`axiom`/`opaque`/`native_decide`/`implemented_by`/`unsafe`/`ofReduceBool`/
Mathlib. `decide` only on closed numerals (hypothesis checks + witnesses). Nothing outside my two files
was edited; the missing `CaseI88…olean` dependency had to be built first (same gate command, 46 s, no
source change). Warnings-as-errors clean; full-file re-check from scratch reproduces the same md5.

## Per-class verdict (`9x/64` honest count: 64/64 atomic classes, family NOT proved)
| class | verdict | obstruction / method |
| :-- | :-- | :-- |
| `case89_S_b1_r5` | **genuinely-new full class** (φ half `already-closed-as case85_S_b1_r5`) | WHITE `o'=o-t`→`W_b0_r4`; BLACK `o'=o+t`→`E_b2_r6`; parity shifts by even `2t`. |
| `case89_S_b1_r6` | **genuinely-new full class** (φ `already-closed-as case85_S_b1_r6`) | WHITE →`W_b0_r5`; BLACK jumps TWO bands, `k'=3`, `o'=o-6t+1∈[1,m+2]`→`E_b3_A_m2` (`X88_r0hi`). |
| `case89_S_b2_A` | **genuinely-new full class** (φ `already-closed-as case85_S_b2_A`) | WHITE →`W_b0_r6`; BLACK needs `o≤m`→`E_b3_B`; the `o=m+1` subcase has `L'>cap88`, closed from `hleg` (`exfalso`). |
| `case89_S_b2_eq` | **genuinely-new full class** (φ `already-closed-as case85_S_b2_eq`) | WHITE `o'=m+6t+1`→`W_b0_r6` (needs `m88_even`); BLACK `L'=m+22t-1>cap88` ⇒ `hleg` inconsistent (`exfalso`). |
| `case89_S_b2_r1` | **genuinely-new full class** (φ `already-closed-as case85_S_b2_r1`) | WHITE `k'=1`, `o'=o-t`→`W_b1_A`; BLACK `L'≤cap88` forces `o≤m88<t≤o`, contradiction (`exfalso`). |
None is false. All five were only *declared* open in `CaseI88`; nothing forced a weakened hypothesis.

## Cross-lane bridge (lead steer, verified at the kernel)
Every shared definition is **`rfl`-identical**: `a88=a84`, `b88=b84`, `m88=m84`, `k88=k84`, `o88=o84`,
`X88=X84`, `c88=c84`, `cap88=cap84`, `phi88=phi84`, `succPQ (a88 t) (b88 t) = succPQ (a84 t) (b84 t)`
(10 axiom-free theorems). The 5 `bridge_*_of_case85` then re-derive each case88-numbered **φ half**
from the `case85_*` kernel proof, so "already closed" is machine-checked, not asserted.
But the 84/85 lane's 63 `case84_/case85_` lemmas state **only** `phi84 … = addPoint …`: none states
reachability (`pred84` there is a `List Bool`/`.any id` predicate, appearing only in the *unproved*
`def caseI84_step_open`). So the `pred88`-membership half — the actual step closure — is new here, and
a `pred84 ↔ pred88` bridge would need a list-vs-15-way-disjunction proof (not attempted, not needed).

## Caveats for whoever assembles the master
1. `case89_S_b2_eq` / `case89_S_b2_r1` (and `o=m+1` in `_b2_A`) consume `hleg`: their black successor
   exceeds `cap88 t`, i.e. those black steps are never *legally* reachable — sound, but the legality
   hypothesis cannot be dropped in the master.  Witnesses `black_branch_over_cap_*_t4` pin this down.
2. 64/64 atomic classes ≠ the family: `phi88_step`, `no_drift_of_depth_cap88` and
   `22t-4+2*((t-1)/2) ≤ H` remain unproved. Not claimed anywhere here.
3. Non-vacuity: 7 `t = 4` witnesses (`cap88 4 = 85`, `m88 4 = 0`), incl. the two-black-band jump
   `case89_S_b1_r6` (`50,south,true → 81,east`) and `case89_S_b2_A` at the cap (`54 → 85`).
4. Audit gap in the 84/85 lane: `#print axioms` covers 3/12 `case84_*` and **0/52** `case85_*` class
   lemmas (its 12 prints are helpers) — its "64 closed" batch is un-audited there; all 5 additions here
   are printed.

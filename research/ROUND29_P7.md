# ROUND 29 — lane P7: second family-17 kernel inhabitant (`N/b3/B`)

- Deliverable: `scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean`
- Class closed (name / t / L / c): **`N/b3/B`** = owning theorem `case91_N_b3_B`,
  at **t = 5, L = 123, c = true**.
- Why this class: it is one of the exactly TWO classes with no `t = 4` inhabitant
  (`N/b3/B`, `W/b2/A_m-1`), so its `∃` is strictly new kernel information, not
  bookkeeping. Its clause is arithmetically empty at `t = 4` (forced `o = 4`,
  parity atom `(4 + 4) % 2 = 1` fails).
- Kernel-inhabitant count after this file: **2 of 72**.

## Gate command (exact)

```bash
cd /root/langtonsant && LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean
```

- **EXIT = 0**; error lines = 0; warning lines = 0; memcap hits = 0.
- **wall ≈ 0.9 s** (imports resolve against prebuilt `.olean`s; head import is cheap).
- **printed/total = 9/9 = 1**; no `private theorem`; no `def : Prop`.
- md5 = `a0959dd611eaca3aaa8032b4d6faf615` (written once, stable).

## Per-declaration axiom rows (from `#print axioms`, 9/9)

| declaration | axioms |
|:--|:--|
| `case93_N_b3_B_ht` | (none — `decide`) |
| `case93_N_b3_B_hk` | (none — `decide`) |
| `case93_N_b3_B_h1` | (none — `decide`) |
| `case93_N_b3_B_h2` | (none — `decide`) |
| `case93_N_b3_B_h3` | (none — `decide`) |
| `case93_N_b3_B_hleg` | (none — `decide`) |
| `case93_N_b3_B_concl` | `[propext, Classical.choice, Quot.sound]` — **inherited** from imported `LangtonsAnt.CaseI91.case91_N_b3_B` |
| `case93_N_b3_B_inhabited` | (none — `decide` + `rfl`) |
| `case93_N_b3_B_class_witness` | `[propext, Classical.choice, Quot.sound]` — **inherited** via `case93_N_b3_B_concl` |

The three `[propext, Classical.choice, Quot.sound]` axioms are NOT mine: they are
the axiom set of the imported theorem `case91_N_b3_B` (confirmed by the round-28
head gate log: `'LangtonsAnt.CaseI91.case91_N_b3_B' depends on axioms: [propext,
Classical.choice, Quot.sound]`). `Classical.choice` is supplied by that imported
theorem, not introduced here. The six hypothesis atoms and the inhabited `∃` are
axiom-free.

## What was proved (kernel)

1. Six hypothesis atoms of `case91_N_b3_B` hold at `(5, 123, true)` — each by
   `decide` on closed numerals, axiom-free.
   (`a86 5 = 44`, `b86 5 = 39`, `m86 5 = 2`, `cap86 5 = 124`, `k86 5 123 = 3`,
   `o = 6`, `succPQ = (79, .west)`.)
2. `case93_N_b3_B_inhabited : ∃ t L c, t = 5 ∧ L = 123 ∧ c = true ∧ <six atoms>`
   — the hypothesis bundle is inhabited (axiom-free).
3. `case93_N_b3_B_concl` — the conclusion of `case91_N_b3_B` at the witness
   (`pred90` membership of `(79, .west)` and the `phi86` advance), via the
   imported theorem.
4. `case93_N_b3_B_class_witness : ∃ t L c, <conclusion>` — the class has a
   kernel `∃`.

## Honest ceiling — what is NOT proved

- `cap86` is still BFS-derived evidence, NOT proved.
- None of the three assembly obligations is closed: `caseI86_step_open`
  (universal step), the drift bound (`caseI86_no_drift_open`), and the q = 7
  full linear-excess bound (`caseI86_q7_full_linear_excess_open`) all remain OPEN.
- 70 of 72 classes still have no kernel `∃` (70 inhabit at `t = 4`, the other
  `t = 5` class `W/b2/A_m-1` at `L = 79` remains unwitnessed in the kernel).
- Nothing is proved for `t > 14` or `t < 4`.

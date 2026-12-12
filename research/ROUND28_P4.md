LANE=P4 FILE=S99StaircaseNetXWitness.lean

# Round 28, Lane P4 — S99StaircaseNetXWitness.lean

## Gate result
- **EXIT = 0** (gate command, run from `scratch-codex/persist-b/`)
- **Wall clock ≈ 8.6 s** (re-run of the exact gate line; `-M1536 -DwarningAsError=true -o`)
- **0 error lines**, **0 warnings**, **0 `sorryAx`**, **0 custom `axiom` declarations**,
  **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `unsafe`**, **0 `implemented_by`**,
  **0 `def … : Prop`**
- **md5 stable**: `c34a273668d79d121ce4b1265c1095ca` before == after
- `S99StaircaseNetXWitness.olean` produced (197 360 bytes)

## File metrics
- Lines: **232**
- `#print axioms` rows: **16 / 16 theorems** (every theorem audited)
- Axiom sets observed (standard Lean axioms only, identical to the repo's own
  `stdHighwaySE_*` witness theorems):
  - `[propext, Quot.sound]` — 7 theorems (pure `omega`/`simp` general laws)
  - `[propext, Classical.choice, Quot.sound]` — 9 theorems (the `decide`
    evaluations on the certified word, the `omega` bound, and the two bridge
    witnesses)
  - **No `sorryAx`, no custom axiom anywhere.**

## Exact integer values computed (kernel-checked, `decide`)
| theorem | statement | value |
| --- | --- | --- |
| `s99_netX_stdHighway_zero` | `staircaseNetX 104 stdHighwaySE 2 1 = 0` | **0** |
| `s99_netX_stdHighway_nonzero` | `staircaseNetX 104 stdHighwaySE 2 87 = 1` | **1** |
| `s99_layer_u2` | `layer (wordPos stdHighwaySE 2) = 2` | 2 |
| `s99_layer_e1` | `layer (wordPos stdHighwaySE 1) = 1` | 1 |
| `s99_layer_e87` | `layer (wordPos stdHighwaySE 87) = 1` | 1 |

The `= 0` pair is the interesting one: `wordPos stdHighwaySE 2 = (1,1)`,
`wordPos stdHighwaySE 1 = (1,0)`, so `netX = 0` and the displacement is
exactly `(0,-1)` — the certified highway really satisfies the bottom-sheet law.

## Bridge inhabitation (both sides, on the certified `P = 104, m = 2` word)
- **`= 0` side** — `s99_bottomSheet_zero_inhabited`:
  `BP130.BottomSheetDisplacement 104 stdHighwaySE 2 1` holds, via
  `s94_bottomSheetDisplacement_iff_netX_zero` and the layer facts
  (`botLayer = -1`, so `layer u = botLayer + 3`, `layer e = botLayer + 2`).
- **`≠ 0` side** — `s99_bottomSheet_nonzero_negated`:
  `¬ BP130.BottomSheetDisplacement 104 stdHighwaySE 2 87` holds
  (net-X is `1`, not `0`).

## General laws of `staircaseNetX` (all `P`, all words — not witness-specific)
- `s99_netX_additive` — telescoping: `netX(a,c) = netX(a,b) + netX(b,c)`.
- `s99_netX_step` — single step `x_{n+1} - x_n = netXStep w n`
  (`.east ↦ 1`, `.west ↦ -1`, `.north/.south ↦ 0`).
- `s99_netX_over_prefix` / `s99_netX_range_formula` — **exact formula in
  departure counts**: `netX(u,e) = Σ_{j ∈ [u,e)} netXStep w j` for `u ≤ e`.
- `s99_netX_bounded` — **bound**: `|staircaseNetX P w u e| ≤ e - u` for `u ≤ e`.
- `s99_x_step_ge/le/bounded` — single-step x-coordinate bound `±1`.

## What is NOT claimed
- **A single computed `staircaseNetX = 0` (or `= 1`) does NOT prove
  `BottomSheetDisplacement` in general**, and does **not** discharge
  `BP127.Branch3B6BlackVCase` or the gap-three residual. It only witnesses
  that the S94 bridge is inhabited on both sides *on the certified standard
  highway `P = 104, m = 2`*, which lies **outside** the still-open `m ≥ 3`
  residual corridor.
- The layer hypotheses of the bridge are checked only for the three concrete
  phases `u = 2`, `e = 1`, `e = 87`; no `∀`-quantified layer law is claimed.
- `s99_bottomSheet_zero_inhabited` is a *witness* at `(2,1)`, not a theorem
  about every consistent word.
- No claim is made about `LaneTwoFold`, `RunReachesGate`, `RunMonotone`, or
  the black-`v` kill — those remain S94 named obligations, untouched here.
- The file owns exactly `scratch-codex/persist-b/S99StaircaseNetXWitness.lean`;
  no other `.lean` file was edited.

# Reduced Quadruple Spiral (`189,381` Black Squares)

A **189,381-square** Langton's Ant quadruple spiral (`r = 4`) obtained by symbolic integer linear programming (ILP + CEGAR) compression of Benjamin Gundersen's (`@404RubberDuck`) first four-lap spiral (`208,649` black squares, commit `2d3283b`).

## Summary

| Metric | Upstream (`208,649`) | This reduction (`189,381`) | Delta |
| :--- | ---: | ---: | ---: |
| Initial black squares | 208,649 | **189,381** | **−19,268 (−9.23%)** |
| Bounding box (`W × H`) | `2,131 × 6,785` (`x ∈ [-473, 1657], y ∈ [-6778, 6]`) | **`2,031 × 5,873`** (`x ∈ [-457, 1573], y ∈ [-5866, 6]`) | `−100 × −912` |
| First 4-lap group | `485,168` steps | **`425,328` steps** | `−59,840` steps |
| 8-lap folding block | `971,360` steps (`+2,048` / 8 laps) | **`852,576` steps** (`+2,048` / 8 laps) | `−118,784` steps |
| Expansion rate | `shift = (−2, 2)` / 4 laps, `lim R(t)/√t = 1/8` | `shift = (−2, 2)` / 4 laps, `lim R(t)/√t = 1/8` | Same spiral |

## Method

Decomposing `four-lap-spiral/checks/words.txt` into its `203` straight `V`-wall run variables (`13,231` `V`-periods = `87.3%` of all steps) and extracting all exact linear constraints—closed-loop closure, pairwise gadget crossings, 45° diagonal preimage-wake alignments (`592` wake edges), and quadrant bounds around a free center `(cx, cy)`—exposes `70` symbolic degrees of freedom. Solving the integer linear program with counterexample-guided lazy separation constraints (CEGAR) compresses `sum(v)` from `13,231` to `11,361` and reduces the preimage depth from `261` to `254`, yielding the exact minimal `189,381`-square starting board.

## Verification

Run the standalone plain-ant 8-lap folding induction certifier and negative control (Python 3.10+, standard library only):

```bash
python3 certify_quad.py quad_189381.txt
python3 certify_quad.py --neg-control quad_189381.txt
```

Expected output:

- `quad_189381.txt`: `189381 squares: PROVED (quadruple spiral, growth=2048)` (`t0=611023`, `lap=852576`, `growth=2048`, `shift=(4, -4)`, `+8360` black squares per 8 laps, `bands=((542, 561), (-2867, -2848))`, exact `4.0001 .. 16.0003` revolutions across the first 4 groups).
- `--neg-control` (flipping `(0, 0)`): `189382 squares: NOT proved (no 8-lap fold pattern)`.

# Reduced Five-Lap Spiral (`472,186` Black Squares)

A **472,186-square** Langton's Ant five-lap spiral (`r = 5`) obtained by symbolic integer linear programming (ILP + CEGAR) compression of `@blueprint202609`'s first five-lap spiral (`2,826,281` black squares, commit `22085b1`, previously reduced by `@CalibratedGhosts` to `2,500,761` black squares by shortening the 20 growing walls).

## Summary

| Metric | `@blueprint202609` (`2,826,281`) | `@CalibratedGhosts` (`2,500,761`) | **This reduction (`472,186`)** |
| :--- | ---: | ---: | ---: |
| Initial black squares | 2,826,281 | 2,500,761 | **472,186** (`−83.29%` vs orig / `−81.12%` vs 2.50M) |
| Bounding box (`W × H`) | `~30,000 × 30,000` | — | **`3,911 × 5,003`** (`x ∈ [-3904, 6], y ∈ [-4972, 30]`) |
| Generation 0 (5 laps) | `4,709,060` steps | — | **`495,300` steps** (`9.5×` faster per generation) |
| Growth per generation | `+640` steps, `+3,532` black | `+640` steps, `+3,532` black | `+640` steps, `+3,532` black |
| Quadrant split lines (`CX, CY`) | `(-14798, -14853)` | `(-8164, -13350)` | **`(-2314, -2419)`** |
| Expansion rate | `shift = (2, 2)` / 5 laps, `lim R(t)/√t = 1/√80` | same | same |

Ant starts at `(0, 0)` facing **east** (`h = 1`), matching `@blueprint202609`'s convention (`x` east, `y` north; white: turn right, flip, step; black: turn left, flip, step).

## Method

In `@blueprint202609`'s `check/formula.txt`, `98.54%` of all generation-0 steps (`145,012` `V`-periods across `390` rows, including `c = 0` fixed walls up to `9,680` units long) are straight `V`-walls. Treating all `390` wall lengths `a_0 .. a_389` plus the split lines `(CX, CY)` as integer variables subject to closed-loop closure, shared-square alignment, same-ray diagonal alignment, and quadrant split inequalities exposes `124` symbolic degrees of freedom. Solving the integer linear program weighted by exact black-carrying ray density with counterexample-guided lazy separation constraints (CEGAR) compresses `sum(a_i)` from `145,012` to `13,332` and the initial board from `2,826,281` to **472,186** black squares.

## Verification

### 1. With `@nasqret`'s independent all-round C++ checker (`five.cpp`)

```bash
xz -dk five_472186.txt.xz
c++ -O2 -std=c++17 five.cpp -o five
./five five_472186.txt five_472186.formula.txt -2314 -2419
```

### 2. With the standalone Python plain-ant & negative-control checker (`verify_five.py`)

```bash
python3 verify_five.py five_472186.txt.xz
python3 verify_five.py --neg-control five_472186.txt.xz
```

- `five_472186.txt.xz` passes 4 full generations (`20` laps, `1,985,040` steps), landing at `(2k, 2k)` facing east with exact `+5.0000` signed revolutions per generation, `+640` steps/generation, and `+3,532` black squares/generation.
- `--neg-control` (flipping `(0, 0)`) fails at generation 1.
- Unmodified upstream `prove.py` reports: `rays checked in all 36292 ; board cells covered 472186 of 472186` → `RESULT the ant follows the formula for every generation` (and `RESULT FAILED` when deleting 1 black cell).

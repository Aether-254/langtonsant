# Every successful FIFO input recurs physically

Use Lean 4.36.0. Pass `bash check.sh "$LEAN_PATH"` an absolute module
search path containing the already built `FoldCycle.olean` and its
transitive dependencies. The check compiles all six local modules in
a fresh directory, treats warnings as errors, and compares the printed
axiom reports.

## Exact signature identity

Work in `LangtonsAnt.FreshPieces.Fold`. Let `v=(m,d)` and suppose only
`test v P l=true`, with no length or height filter. This already gives
`m>0` and `P>0`. For **every** natural k with `k*m ≥ P` and **every**
horizon `n ≥ P*k`, `test_recurs` proves that on `seed P l` the ordered
east-entry heights at cut `k*m` through horizon n equal

```
(0 :: l).map (fun y => y + k*d).
```

The list includes repetitions and is in chronological order, not up to
cyclic permutation. The entry list uses step indices less than n; the
height is observed at the corresponding arrival one step later.
`test_signature` states explicitly that the first arrival height is
`k*d` and the normalized suffix is l.

The artificial placements used to build the seed are **not** asserted
to be an actual past. Their finite launch histories supply an auxiliary
ledger. `test_balance` identifies the construction histories at Y with
the shifted histories at Y+m including the first terminal period.
Iterating this identity gives `test_visits`; the auxiliary part is empty
at every sufficiently far cut, leaving only genuine future observations.

## Automatic pruning of candidate lists

* `test_palette`: every pairwise difference of heights, including
  the implicit zero, belongs to the finite even palette.
* `accepts_iff`: for one supplied list, the pairwise height check may
  be dropped when retaining the length quota and `test`.
* `test_mass` exhibits exact total east traffic at arbitrarily far
  panels with the given input as their first residue. `test_floor`
  accepts any eventual lower bound on east traffic at the other cuts.
* `test_length` gives `4 * l.length + 2m ≤ P`, with equality for m=1
  by `test_one_exact`.

These are structural constraints for successful lists. They do not
enumerate a new period band or prove all finite boards translate.

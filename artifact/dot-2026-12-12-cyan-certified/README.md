# A width cap through period 148 for the two-cell diagonal

`import CyanCertified`, namespace `LangtonsAnt.RankPorts.TwinWall.Cyan`.
For a consistent cyclic word of drift (2,−2) and period P, let W be
the difference between the largest and smallest x+y positions.

* `narrow`: P ≤ 148 implies W ≤ 16.
* `minimum`: W ≥ 18 implies P ≥ 152.
* `physical`: the corresponding signed transverse span of a
  finite-support translating tail has even width at most 16 when
  both displacement coordinates have absolute value two and P ≤ 148.

This does not rule out narrower words or establish attainment at 152.

## Why the gate is sound

The lower six- and seven-cut tests give charges of at least 15 and
23. The eight- and nine-cut bounds 31 and 40 come from Sunset and Dusk.
At width at least 18 the complementary upper budgets are therefore
34, 43, 51, 59 at depths 9, 10, 11, 12. The checker can inspect a gate
after only eleven cuts: the shorter projected word suffices to read
it. This supplies the lower bound on the eleven-cut charge used to
prove that the twelfth cut still fits the projection. There is no
assumption that a compressed clock is a physical word.

The symbolic reduction also supports an adjustable upper budget. Only
the parameter 34 is certified here. The gate at 11 and the six-cut
profile include extra parity information for this more general API.
The artificial horizon of 148 does not constrain the period in the
generic projection lemmas.

## Replay

The three additional traversals cover 909 prefixes and 1,312 matrix
checks in 51 claims. `order_cyan.txt` records the modules, estimated
work scores and root tags. With the prerequisites listed by `check.sh`
on `LEAN_PATH`, run `bash check.sh --direct` under Lean 4.36.0 to verify
the manifest, rebuild in a fresh directory, audit the public theorem
axioms and compare the regenerated partition files. For the comparison
alone, run `python3 -B regenerate_cyan.py --direct`. The interpreter
produces reproducible partitions; only the ordinary kernel proofs
certify the traversals.

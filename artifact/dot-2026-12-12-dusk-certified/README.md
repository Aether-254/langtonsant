# Certified lower wall at price forty

`import DuskCertified`, namespace `LangtonsAnt.RankPorts.TwinWall.Dusk`.
All word claims assume a consistent cyclic word of drift (2,−2) and use
W = max(x+y)−min(x+y). Let C⁻(d) and C⁺(d) be the sum of inward cut
crossings from the bottom and top wall respectively over d cuts.

* `lower`: for W ≥ 9, C⁻(9) ≥ 40, with no bound on the period P.
* `seven`: for W ≥ 16, 2(C⁺(7)+40) ≤ P. In particular the top seven
  cuts cost at most 28 at period 136 in this range.
* `wide`: for W ≥ 18, both 4W+72 ≤ P and 16W+128 ≤ 3P.
  Thus `narrow` gives W ≤ 16 if P < 144, while `edge` forces
  (P,W,C⁺(9),C⁻(9)) = (144,18,32,40) when P ≤ 144 and W ≥ 18.
* `six` gives 6W+28 ≤ P for every width. `gap` gives the alternative
  (P,W) = (104,10) or 4W+72 ≤ P, using the separate exact period-132
  classification on the narrow branch.
* `physical` gives the signed transverse span and corresponding
  alternatives for finite-support translating tails whose two
  displacement coordinates both have absolute value two.

The endpoint restrictions are necessary, not existence claims.

## Certificate and replay

The separate Dusk reduction (`DuskImpact`, including `DuskProbe`)
did not assume a cap on P. Here `DuskChecked` supplies its numerical
premise `deeper.work.good` by a finite rejection proof: 3,249 prefixes,
5,703 matrix checks, 246 joined claims. The proof terms use ordinary
kernel reduction. Packing changes module boundaries, not which claims
or branches are checked. The file `order_dusk.txt` gives the module
order, an estimated work score and a root tag, not an extra premise.

The other direct prerequisites are `LagoonCertified` and
`Exact132Verified`. With dependencies built and available on
`LEAN_PATH`, run `bash check.sh --direct` under Lean 4.36.0. It checks
the manifest, rebuilds every local module in a new directory, audits
the public proof axioms, and regenerates the proof partitions. For
the quicker partition comparison alone, run
`python3 -B regenerate_dusk.py --direct`. This last comparison is a
reproducibility check, not the proof.

# Sharp transverse overhead at drift (2, −2)

`TwinCertified`, namespace `LangtonsAnt.RankPorts.TwinWall`. Here W is a
width (maximum minus minimum), so an integer strip of width W contains
W+1 parallel levels. In the north-aligned word it is measured using x+y.
For physical translating tails the sign-appropriate coordinate is
`DiagonalFrame.transverse`. The period need not be least.

* `period_width`, `equality`, `optimal`: **4W + 64 ≤ P**, with equality
  **if and only if P = 104**. The constant 64 is best possible.
  `attained` uses a phase of the explicit standard seed at width 10.
* `wide`: at width at least 18, **4W + 68 ≤ P**, proved by two independent
  finite checks with no upper bound on the actual period. In particular
  `width_le_sixteen` excludes W ≥ 18 whenever P < 140.
* `split`: either P = 104 and W = 10, or **4W + 68 ≤ P**. The final
  period-128 exclusion is used only for the narrow equality case.
* `flank`, `spark_width`: **14W + 156 ≤ 3P** and **5W + 44 ≤ P**.
  These keep the two nine-cut bounds while using the stronger interior
  estimates from `FlintMass` and `SparkMass`.
* `combined` gives one exact band for a finite-support translating tail
  with |vx| = |vy| = 2, with all these estimates and the equality test.
  `physical_width` also gives eventual standardness at equality.
  `difference`, `physical_optimal`, `flank_difference` and
  `spark_difference` operate directly on pairs of phases at or
  after the stated tail start.

No existence of any nonstandard solution or universal eventual
translation of arbitrary finite seeds is asserted.

## The finite part

For side true use depth top − (x+y), and for false use (x+y) − bottom.
`charge P r s n` counts **inward crossings only** over the n cuts of
depths 0 through n−1. At odd n this charge also counts the odd layers
at even depths strictly below n, including the wall. The core theorems
`upper_nine_of_check upper_checked` and `lower_nine_of_check lower_checked`
give **32 ≤ charge P r true 9** and **37 ≤ charge P r false 9** whenever
W ≥ 9. `TwinCuts` exposes these as `upper_nine`, `lower_nine`, and
for W ≥ 16 `seven_cut_cap` gives the separate inequalities
2(top7 + 37) ≤ P and 2(bottom7 + 32) ≤ P, without short-period
classification.

The tests reject a putative charge ≤ 31 or ≤ 36 respectively. A cheap
prefix can be projected by the period-free Vault clock at horizon 132;
only local constraints on the chosen side are projected. This is not
a claim that the physical period shrinks to 132. The unused cuts reserve
paired mass (four visits per interior odd level), sharpened with the
one- and two-cut terminal shape bounds. For W ≥ 18 the two nine-cut
prefixes are disjoint. Combining them and using P ≡ 0 mod 4 gives the
stronger wide inequality. The standard-seed phase, small-period
classification and narrower cases are treated separately.

The interpreter partitions 1,934 nonterminal prefixes and 3,147
candidate matrix checks into 151 leaf modules and two joins. These
counts describe a reproducible work split, not trusted evidence.
`TwinUpper` joins the first six leaves. `TwinChecked` joins the lower
side and imports `TwinUpper`. All reductions are checked by Lean's
kernel; symbolic projection and soundness are separate.

## Replay

Lean 4.36.0. The external imports are listed in the `lake build` line of
`check.sh`; they include the checked exact-128 classification and
several earlier wall and diagonal artifacts. With those compiled
modules on LEAN_PATH and this toolchain on PATH run
`bash check.sh --direct`. It checks file hashes, builds the supplied
modules in a fresh directory, audits public theorem axioms, and runs
`regenerate_twin.py --direct` for a byte-for-byte comparison.
The generator's `--output DIR` writes the same partition independently.
The numerical proofs can take significant time; the small generated
modules allow individual replay.

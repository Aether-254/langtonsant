# Reflected first-wall continuations and a single remaining slope

Let a finite-support ant eventually stay in B ≤ ax+by ≤ B+W, with
a,b positive and unequal. Then **8W ≥ 117 min(a,b)**.

More precisely, if **3W < 44 min(a,b)**, then for some m>0,

    a=9m,  b=8m,  117m ≤ W < 118m,

and the very same run lies eventually in an integer strip of span
117 with primitive normal (9,8). Thus the *only* remaining normalized
case below 44/3 is **(9,8,117)**. This does not prove that case exists,
nor that its classifier succeeds. There is no diagonal classification
claim here.

Import `BastionCertified`. The main statements in
`LangtonsAnt.Oblique` are `Tube.bastion_gap`, `Tube.bastion_ray`,
`consistent_bastion_gap` and `Test.bastion_threshold_iff`. The last
proves an equivalence between the single finite classifier at (9,8,117)
and the stronger uniform bound 3W ≥ 44 min(a,b) for unequal positive
normals. It does not run the large classifier.

## Proof

* In the reflected view a first out-of-band position in column 7 at
  height 11 has a completely determined local continuation. The old
  tape supplies all in-band bits to the right of the cut; outer bits
  are still fresh black. A second mask records every subsequent flip.
  Column zero is read only at height −1, never from an unknown cell.
* Each supplementary test either keeps the first hit in the short
  range through column 6, or checks such a continuation within a
  budget of 128 steps. The latter test fails on exhaustion, on any
  untracked read, or on escape before a proved floor or roof breach.
  As in the earlier wall tests, pre-exit timeout and transfer are
  handled by the original reflected dictionary, not by this test.
* For c=a−b>0 and g=gcd(2a,c), the geometric consequence is
  14a ≤ W+8c+g or 15a ≤ W+10c+g. The second inequality alone gives
  W ≥ 15b. The first and the wedge bound imply 8W ≥ 117b. Below
  44/3 one must have 2g>c, hence g=c; divisibility leaves 2a=18c.
  The other orientation already has 3W ≥ 44a by the pinnacle proof.
* The input is the existing reflected dictionary of 62,309 rows.
  Python generates the partition into 122 modules of checks, with
  at most 32 rows per kernel reduction. The coverage and continuation
  proofs are both in Lean. No simulation is trusted.

## Reproduction

Lean 4.36.0, Python 3 (standard library), bash, sha256sum. Supply
an absolute colon-separated LEAN_PATH containing `PinnacleCertified`,
`TripleWidth` (for `Tube.unscale`) and their transitive imports,
including the original `MirrorDictData` and generated dictionary
modules. The build directory must be empty.

```sh
bash check.sh "$prior_lean_path" /path/to/empty-build
```

The script checks source hashes, regenerates the partition, compiles
serially with warning-as-error and compares the axiom audit verbatim.

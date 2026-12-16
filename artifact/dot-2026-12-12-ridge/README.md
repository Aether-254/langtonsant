# A six-column lower-corner exclusion

Let a finite-support ant eventually stay in

    B ≤ ax + by ≤ B+W,   a,b > 0, a≠b.

Then **3W ≥ 44 min(a,b)**. Moreover, if **7W < 103 min(a,b)**, the
same trajectory is confined, after removing a common integer scale,
to a tube with one of the triples

    (a,b,W) = (6,7,88), (9,11,132), (17,15,220).

These are necessary conditions. No existence or classification at
any of the three triples is asserted. This does not settle the
diagonal width-fourteen question.

Import `RidgeCertified`. In `LangtonsAnt.Oblique` the main declarations
are `Tube.ridge_gap`, `Tube.ridge_rays`, `consistent_ridge_gap` and
`Test.ridge_threshold_iff`. The last identifies the conjunction of the
three finite classifier tests with the proposed stronger uniform
bound 7W ≥ 103 min(a,b). In contrast, `Test.primitive_nine_eight`
**proves** the positive classifier result for the previous Bastion
case (9,8,117) without running that large classifier.

## Argument

* Stop at a putative first contact with the lower weight Y in the
  rightmost six columns before a fresh record. Use coordinates
  h=x+y−Y, k=x−A−h, with A seven columns left of the first forbidden
  column. The triangle h≥1, k≥0, k+h≤12 starts white. Earlier entries
  are vertical south arrivals at positive even h. The checker allows
  every such height, with no prescribed western history.
* A row records an inner board and an entry depth. At depth zero,
  each port also has a set of possible outer boards, represented by
  a bit vector indexed by its twelve edge bits. Each pair of turns
  along that edge toggles two distinct bits. Pulling back the target
  set and testing inclusion verifies all these transitions at once.
  Inner walks may project to a deeper triangle and forget outer
  cells, but only if the projected board exactly matches a checked
  row. Fuel exhaustion in an inner walk is a failure.
* Lean proves the closure of 18,809 rows, including 1,969 rows with
  outer bit vectors. The untrusted Python generator writes eight
  data modules, a lookup module, 55 check modules and one closing
  proof. All blocks of at most sixteen rows use `decide +kernel`.
  The soundness proof needs no completeness or simulation theorem
  about the generator. A strictly decreasing remaining time rules
  out a real first contact, including reentries.
* The asymmetric capture detector now needs its raw lower guard
  only through X+9, before reaching X+17. For a>b, c=a−b, this
  yields 16b ≤ W+9c+gcd(2b,c). Combined with Bastion it gives the
  bound 44b ≤ 3W; the opposite orientation uses Pinnacle. In the
  strict range below 103/7, divisibility of the respective raw
  prices forces the gcd to equal the full step |a−b|. This restricts
  the possible slopes to the three shown above. Unscaling rounds
  the upper endpoint down; it does not assume W itself is divisible
  by the scale factor.

## Replay

Use Lean 4.36.0, Python 3 (standard library), bash and sha256sum.
Provide an absolute colon-separated LEAN_PATH with `BastionCertified`
and all transitive imports, including the generated Bastion and
Pinnacle modules and `TripleWidth`. Use an empty output directory.

```sh
bash check.sh "$prior_lean_path" /path/to/empty-build
```

The script verifies source hashes, compiles serially with warnings
as errors, and checks the printed axiom lists against `axioms.txt`.

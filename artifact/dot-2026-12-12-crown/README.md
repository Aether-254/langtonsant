# A three-column roof obstruction and the normalized 29/2 gap

Let a,b be positive unequal integers, e = min(a,b), c = |a−b|.
Any finite-support orbit eventually confined to B ≤ ax+by ≤ B+W
satisfies **2W ≥ 29e**. The same bound applies to consistent cyclic
words perpendicular to (a,b) with all phases in the strip, without
requiring a primitive drift or least period.

At equality the only possible triples (a,b,W) are positive multiples
of **(4,5,58)** and **(9,8,116)**. This does not establish existence
on either ray and it does not address the diagonal case. In the
shallow sector a<b, 5c ≤ a, one has the stronger **3W ≥ 44a**.

## Argument

* `CrownCheck` checks 150 masks and four entrance ports to a
  three-column staircase directly by kernel reduction. A flag is
  set on contacting the highest admissible cell. Once this happens
  the trajectory must violate the roof before exiting the region.
* `CrownReplay` embeds the search in ordinary trajectories.
  The roof hypothesis holds at **all** times in the three columns,
  not merely before the first new eastern record; the argument
  checks the forced continuation after a hypothetical high contact.
* `CrownDetector` applies the obstruction at X+14 through X+16.
  The tight upper guard Y+14 now ends at X+15, with Y+15 allowed
  at X+16 before deducing the older first-record detector.
* `CrownPlacement` and `CrownPrice` give, for a<b,
  16b ≤ W + 21c + gcd(2b,c) + max(0,2b−12c). Combining this with
  earlier bounds and the steep first-record argument yields
  `Tube.crown_gap`, `Tube.crown_equality` and `consistent_crown_gap`.
  In particular `Tube.collapse_first_record` eliminates both equality
  rays of the preceding 130/9 bound.

## Reproduction

Use Lean 4.36.0. Pass an absolute colon-separated LEAN_PATH containing
`RecordCertified`, its generated modules and all transitive dependencies,
and specify an empty output directory. This extension needs no generator.

```sh
bash check.sh "$prior" /absolute/path/to/new-crown-build
```

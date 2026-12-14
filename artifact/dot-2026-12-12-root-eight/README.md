# A universal local-time ceiling and sharp prefix obstructions

Namespace `LangtonsAnt.RangePower.Root`. V(s,n,p) counts queries of
p at times 0 ≤ i < n. No terminal query, finite-support, starting-site
or heading assumptions are implicit.

* `eight_windows`: **42 V ≤ 5 n + 111** at every site on every window
  of length n, for any initial board. Thus the uniform asymptotic upper
  frequency is at most 5/42, strictly below 1/8. The additive constant 111
  is optimal at this slope, even on finite boards: `eight_witness` has
  eight visits in 45 queries. No optimal asymptotic slope is asserted.
* `eight_bad_prefix`: some k from 1 through 81 has 8 V(s,k,p) < k.
  The deadline 81 is optimal: one finite board has 8 V ≥ k on every
  prefix through 80. Equivalently, `eight_exact` holds.
* More generally, for natural coefficients with 5 L < 42 c and
  8 c ≤ L, a board and site satisfying c k ≤ L V on **every** k ≤ n
  exist iff c n ≤ 10 L (`interval_exact`). One fixed canonical finite
  board works for the whole interval (`interval_finite` and
  `interval_witness`). At the lower endpoint, the **strict** test
  5 k < 42 V for every positive k ≤ n is attainable iff n ≤ 83
  (`eight_strict_exact`). These statements concern all the prefixes
  together, not just the value at n.

## Proof and replay

* `RootPartial` and `RootSearch` give an exact generic decision procedure
  for bounded tests and a semidecision characterization of any positive
  rational strict gap (`obstruction_iff`). Querying an unknown site
  branches on both possible bits. Completion and restoration are proved.
  The alternating axes give a sound minimum delay before the next visit.
* The separate faster upper-bound verifier in `RootTape`, `RootCredit`
  and `RootCeiling` uses paired zig-zag coordinates and two unbounded
  natural-number masks. On paths with credit 42 V − 5 k positive at
  every nonempty prefix, the checked caps are ten hits and credit 111.
  A delay exhausting the credit safely cuts a branch. Deleting a prefix
  of nonpositive credit gives the universal estimate by induction.
* `RootPacket` and `RootEightCert`: 70,883 search nodes, split into
  28 kernel reductions joined by 53 checked rules. Every child tape and
  credit transition is verified by Lean. The Python splitter is only
  a reproducibility aid: deleting it still leaves a complete Lean proof.
  `RootPlayback` and `RootExamples` check the two concrete finite boards.
  `RootEight` states the quantitative results.
* Use Lean 4.36.0, Python 3, compiled `RootUniform` and its dependencies.
  Run `sha256sum -c SHA256SUMS.txt`, then
  `bash check.sh "$PREREQUISITE_PATH"`. The script regenerates and
  compares the split proof, checks all ten strict modules in a temporary
  directory, and compares all 61 public theorem axiom reports. The
  numeric certificate itself uses only propext.

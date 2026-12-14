# Escape in time from any eleven sites

Namespace `LangtonsAnt.RangePower.Root.Phase`. For any board, pick an
arbitrary window of n **queries**, omitting the terminal pose. Let E
count query times outside a list of m cells. The list can depend on the
entire window and need not be connected. Repetitions count against m.

* `any_list`: (12−m) n ≤ 84 E + 1776 (natural subtraction).
* Smaller allowances at the top three sizes:
  * m ≤ 9: 3 n ≤ 84 E + 1395;
  * m ≤ 10: 2 n ≤ 84 E + 1014;
  * m ≤ 11: n ≤ 84 E + 507.
* `eleven_windows` states the last inequality for an arbitrary start
  time T. Thus at least a fraction 1/84 must lie outside, up to the
  displayed uniform additive error. This concerns time, not distinct
  exterior sites. No optimality is asserted.

## Method

Every four consecutive queries visit the four coordinate-parity classes
once each. For a single class containing k chosen sites and I visits to
them, `per_hue` gives

    84 I ≤ min(k (10 n + 222), 21 n + 63).

The first line adds the RootEight site bounds. The second is the class
capacity. Their transition falls between two and three sites for long
windows. Bounding these costs by an affine function valid at every
integer k gives the total escape inequality. `chord` and `floor_pay`
give two complementary improvements, one from the class ceiling and
one from the full four-query blocks.

More generally `escape` applies to any point bound
4 A V ≤ B n + K with A = 2 B + δ, δ ≤ B. Its conclusion is

    (12−m) δ n ≤ 4 A E + 4 max(2 K, 3 A).

All the proofs work for a single window with the point bound, without
requiring a uniform assumption on other windows.

## Replay

Use Lean 4.36.0 with compiled `RootEight` and its transitive dependencies.
Run `sha256sum -c SHA256SUMS.txt`, then `bash check.sh "$PREREQUISITE_PATH"`.
Six modules rebuild with warnings fatal and all 28 theorem axiom reports
are compared exactly.

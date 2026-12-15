# Exact cost of discovering distinct sites with a finite black list

Import `SnowStrip`, namespace `LangtonsAnt.Oblique.Clock.Snow`.
Let V(n) count **distinct** sites queried strictly before n, W(n)
those that were initially white, and B the initial black count.
No assumption is made about the initial heading or position.

For **natural** coefficients a,b, the following inequality holds
for every finite start and all n:

    8V(n) ≤ 5n + aB + b

if and only if **a≥8, b≥16 and a+b≥25** (`exact_set`). The same
characterization holds for the length of a possibly redundant
black list (`exact_list`). In particular the two minimal pairs are
(8,17) and (9,16).

* The (8,17) bound follows from `SnowCheck`. On a blank board its
  suffix automaton loses at least one credit by step eight; this
  sharpens the no-ink intercept to 16 and yields the other bound.
* The blank board reaches V(8)=7. One mark at (0,1), with the ant
  initially facing north at the origin, gives V(11)=10.
* With exactly k marks at (−2j,0) for 0≤j<k, the first 8k updates
  visit exactly 6k distinct sites, 5k initially white. The proof
  follows this family for every k, including zero. Each further
  block starts two columns to the west, with precisely the required
  unvisited region ahead.

Consequently aW(n)≤bn+C for a constant uniform over all finite
starts and times is possible iff 5a≤8b (`optimal`). The witness for
sharpness varies with n; it does **not** show that one fixed finite
start has a limiting discovery rate of 5/8. In the V(n) examples
the mark budget grows with the time horizon.

Run `bash check.sh` to verify the manifest and replay the Lean
4.36.0 sources and audit.

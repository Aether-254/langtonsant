# Coalescing a fresh-cut prefix before counting the remaining symbols

For an eventually confined finite-support orbit in a strip B≤x+y≤B+10
there is a translating period p, drift (m,−m), satisfying

    0 < |m| ≤ 4,573,291,077,489,420
    0 < p ≤ 138 |m| ≤ 631,114,168,693,539,960.

The theorem is Prefix.compressed_bounds in the namespace
LangtonsAnt.DiagonalStrip.Fresh. This is a reduction by a factor over
110 from the 35-letter multinomial count. The result bounds **an**
available period, not arbitrary multiples. It does not establish capture
or identify all admissible periods.

* PrefixBoard: start sufficiently far east, in a half-plane that has
  always been white at time zero. The five east-entry heights relative
  to the floor are 2,4,6,8,10 and their crossing capacities are
  3,10,15,6,1 (FreshEntries). On the first visit to **any** new column
  the earlier first_east_six theorem rules out both low entries.
  Track every east-side cell using its bit at index 11*x+h, with x the
  relative column and h the relative height. There is no artificial
  horizontal window. While west of the cut, the east board stays fixed.
  Each checked excursion either exits west with updated board and
  capacities, or contradicts confinement or the fresh-record restriction.
  Exhausting the checker fuel cannot discharge a branch.
* PrefixTables: the Lean kernel checks all possible transfers through
  eight complete east excursions. The successive frontiers have sizes
  1,3,11,24,49,90,165,300,542. Every actual east-escaping trajectory
  satisfying the hypotheses reaches a certified row in the final frontier.
  These are overapproximations, not assertions of physical realizability.
* PrefixTail: for each row, pad the remaining signature to exactly the
  remaining quotas. Count the multiset permutations separately for that
  row. Identical codes imply identical aligned east boards and a common
  future, even when the discarded prefixes have different order. The
  pool is symbolic: we never enumerate its quadrillions of padded words.
* PrefixBounds: apply the bounded collision lemma, rotate if needed,
  shift past the transient, and invoke the fresh per-period coefficient.
  The Python generator is optional and outside the trust base.

Build after TightFreshFront and FreshPeriod (including their import
closures). No additional Lake targets. Run, with LEAN_PATH set to those
oleans, the output directory and the repository Lake oleans:

    for f in PrefixBoard PrefixTables PrefixTail PrefixBounds; do
      lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
    done

Run python3 make_prefix.py to reproduce PrefixTables.lean next to the
script. The kernel checks the finite transitions and counts; neither
native_decide nor extra axioms are used.


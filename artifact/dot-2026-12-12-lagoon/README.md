# Sixfold width clock for every diagonal winding

For any consistent cyclic word of period P, drift (k,−k), and span
W = max(x+y)−min(x+y),

    6 W + 2 (k mod 2) ≤ P + 8.

This includes arbitrary winding and either sign. At |k|=2 the two
existing wall clocks strengthen the estimate to

    6 W + 24 ≤ P.

Neither claim concerns attainability or existence. Both transfer to
finite-support translating tails with any signed diagonal displacement
and to every pair of times on such a tail.

## Where to import

* `LagoonUniversal` supplies `LangtonsAnt.OddTransit.Lagoon.period_width`,
  `physical_width`, and `difference`. It imports Coral for absolute
  winding at least three. This proof does not depend on the numerical
  nine-cut wall clocks.
* `LagoonSplice` gives `Lagoon.splice` for two lanes. Given an incidence
  tally M, odd cut indices 1 ≤ d ≤ n ≤ W, M(d) ≥ a and M(n)+c ≤ P/2,
  it proves 2(a+c)+6(n−d) ≤ P+8.
* `LagoonCertified` adds `LangtonsAnt.RankPorts.TwinWall.lagoon_charge`,
  `lagoon_width`, `lagoon_physical` and `lagoon_difference`. It imports
  TwinCertified to supply the existing lower and upper nine-cut charges
  of at least 37 and 32. When W ≥ 18, the splice gives 6 W + 22 ≤ P,
  which rounds up by two since W is even and P is a multiple of four.
  The earlier 4 W + 64 ≤ P suffices for W ≤ 16.

## Proof of the two-lane case

A low odd row has at most seven visits. Start with the six-unit
Coral tariff. If its two transit lanes differ and one matched white
lies on each face, transfer one unit from the up face to the down
face before capping at four. This pays for the four-white seam that
could not be eliminated at winding two. Two new finite proofs with
the Atoll sparse cycle exclude the remaining low/low deficits.

The Harbor parity tag is extended to an arbitrary face, using the
total number of crossings and the two lane-zero port counts. The
two facing tags coincide across each seam, and the sum of a row's
tags agrees with its visit count modulo two. On an eight-visit row,
a pair of zero tags calls for three units up and five down; two one
tags cost four each. On nine visits the tags differ, so at most one
five-unit price is needed. A low opposite face that would demand more
forces at least nine visits by Reef. Each seam is thus paid in full.

At the exposed wall the outward ports are empty. Transport of that
zero mark fixes the parity of the wall count in terms of the first
interior face. This leaves four units of credit on either end after
paying for the two interior-facing tickets, completing the all-winding
inequality without numerical wall searches.

## Replay

With the prerequisites listed in `check.sh` available on LEAN_PATH,
run `bash check.sh --direct`. Alternatively run
`bash path/to/check.sh .` from a repository containing them. The script
checks the source manifest, compiles in a temporary directory with
warnings as errors and checks the ordinary axiom list for each public
theorem. Loading the existing TwinCertified dependency takes more
memory than the preceding local proofs.

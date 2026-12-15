# Verification map: finite-support Langton ant progress

## Exact folded search for a specified period

The [FIFO fold](../dot-2026-12-12-fifo-fold/) removes excursions
outside a fresh panel from the search description. Its
[constructive converse](../dot-2026-12-12-fifo-exact/) makes the
Boolean test exact for existence of a finite-support translating
seed with the given positive eastward displacement and period.
The [compass roster](../dot-2026-12-12-fifo-compass/) checks arbitrary
signed displacements, gives an exact finite list for each fixed
positive period, and checks a concrete nine-height input for the
104-step seed. This is a decision criterion at fixed period, not
a method shown to be efficient at large periods and not a proof
that every initial seed eventually translates.

The [reference reconstruction](../dot-2026-12-12-fifo-reference/)
matches any physical translating tail sufficiently far along by
the read sequence and the appropriate shared eastern region.
[Recurrence](../dot-2026-12-12-fifo-recurring/) tracks the exact
chronological normalized list, including repetitions, across
sufficiently far drift-spaced cuts. [Class bounds](../dot-2026-12-12-fifo-class/)
show that a read block determines the input at a fixed phase and
bound how many distinct lists can share a cyclic read block. The
[intrinsic route criterion](../dot-2026-12-12-fifo-intrinsic/)
characterizes a successful fixed-period test by a positive circuit of
physically witnessed adjacent-cut transitions; it does not assume that
an arbitrary numerical circuit has such witnesses. Subsequent
[executable graph criteria](../dot-2026-12-12-fifo-graph/) and
[fixed-horizon catalogues](../dot-2026-12-12-fifo-catalogue/) are finite
without inputting a drift or period. A [fresh snapshot](../dot-2026-12-12-fifo-snapshot/)
can force immediate translation before its entrance is known to be final.
[Uniformly bounded terminal gaps](../dot-2026-12-12-fifo-gaps/) suffice
for eventual translation under the stated fresh-half-plane assumptions;
[the two-speed detector](../dot-2026-12-12-fifo-race/) finds the earliest
accepted signature and its primitive circuit without a visited-table.

## Strongest recent results

* [Four-column crossing capacity](../dot-2026-12-12-loom/) proves that
  at most 21 crossings of any fixed horizontal cut occur in a window
  confined to four columns, even on an infinite background. The bound
  is sharp with finite ink; a walk confined forever escapes vertically
  in one direction, without necessarily following a highway.
  [The exact extremal duration](../dot-2026-12-12-loom-time/) shows
  that realizing all 21 crossings takes at least 161 moves, attained
  by the same finite board.
* [Below 136 steps](../dot-2026-12-12-period-135/), the only positive
  finite-support translating or eventual read period is the standard
  104. The exact 132-step case is closed: the two-wall bound excludes
  widths at least 16 and 220 checked kernel partitions close the width
  14 case. The [short width roster](../dot-2026-12-12-short-width-roster/)
  leaves signed two-cell diagonal displacements at widths 14 or 16 as
  the only open 136-step candidates; the 136-step case is not decided here.
  Earlier checked cutoffs are [below 132](../dot-2026-12-12-period-131/)
  and [below 128](../dot-2026-12-12-dawn/).
* [The global three-axis exclusion](../dot-2026-12-12-halo/) proves
  that either absolute drift component being three forces period at
  least 150, without a strip bound or a condition on the other
  component. Every positive period below 150 therefore has both
  absolute components at most two. This independent certificate
  supersedes the open three-cell numerical strip cases below.
  [The updated roster below 148](../dot-2026-12-12-halo-roster/) leaves
  only the standard period 104 and possible periods 136, 140 or 144 with
  signed two-cell diagonal drift. It also fixes the paired nine-cut charges
  to six explicit combinations when a remaining 140/144 word has width 18.
  [Finite checks for 140 and 144](../dot-2026-12-12-paired-140-144-reduction/)
  handle the exact widths 14, 16 and 18. Their semantic reductions are
  verified; the interpreter closed all roots, but the numeric kernel
  replays are not yet complete.
  [One compressed shape atlas](../dot-2026-12-12-shared-chart-136/)
  now suffices for all three horizons: a verified 136-tick chart transfers
  to 140 and 144, leaving only their distinct deeper scans. The separate
  [Dusk reduction](../dot-2026-12-12-dusk/) isolates the lower-nine charge
  check and does not assume its numerical success.
* [Three-cell diagonal drifts](../dot-2026-12-12-crest/) obey
  `4W+70 ≤ P`, with no restriction on period. The
  [short three-cell roster](../dot-2026-12-12-crest-roster/) leaves
  widths 14/16 at period 138 and 14/16/18 at periods 142 and 146.
  [Exact 138-step reduction](../dot-2026-12-12-crest-138-reduction/)
  proves the soundness of two finite tests for the two period-138
  widths. [The width-16 exclusion](../dot-2026-12-12-crest-138-width16/)
  is fully kernel-checked and also rules out width 18 through period
  146 using the same certificate. The separate width-14 scan at 138
  was not needed after the global three-axis exclusion above.
  [Width-16 tests for periods 142 and 146](../dot-2026-12-12-crest-later-reduction/)
  are Lean-checked alternative reductions with closed interpreter
  preflights. The global exclusion above does not require their
  standalone numerical replays.
  [Gulf](../dot-2026-12-12-gulf/)
  strengthens the large-width three-lane slope to `11W+76 ≤ 2P`.
  [Pelagic](../dot-2026-12-12-pelagic/) recovers the coefficient 11
  for every nonzero diagonal winding, giving `11W ≤ 2P+14`
  without fixing a lane count.
  [Reef](../dot-2026-12-12-reef/) forces at least nine visits to the
  facing odd row in the unaligned, saturated two-white roster case,
  for any positive diagonal winding at least two.
  [Atoll](../dot-2026-12-12-atoll/) strengthens the all-winding
  inequality to `17W ≤ 3P+24`, improving the previous slope
  for widths above six without any bound on the winding.
  [Atoll's three-cell specialization](../dot-2026-12-12-atoll-crest/)
  adds the period-free condition `17W+104 ≤ 3P` for winding three.
  [Coral](../dot-2026-12-12-coral/) gives `6W+2(k mod 2) ≤ P+8`
  at diagonal winding magnitude at least three, and `6W+30 ≤ P`
  specifically at winding three.
  [Lagoon](../dot-2026-12-12-lagoon/) extends the six-unit bound to
  every nonzero diagonal winding, and strengthens it to `6W+24 ≤ P`
  for the two-cell diagonal displacement. [A charge form](../dot-2026-12-12-lagoon-clock/)
  gives at least 3(n−d)−4 additional charge between any two odd cuts.
  The [general exact diagonal frame and parity ledger](../dot-2026-12-12-diagonal-ledger/)
  describe any signed equal-component drift and its actual attained
  width, not just a containing strip. The [thin-row](../dot-2026-12-12-light-rows/)
  and [nine-halves](../dot-2026-12-12-ember/) inequalities apply to
  all nonzero signed diagonal windings. [Flint](../dot-2026-12-12-flint/)
  strengthens the latter to `14W ≤ 3P+12`; [the three-cell splice](../dot-2026-12-12-flintcrest/)
  also gives `14W+166 ≤ 3P` at signed drift magnitudes `(3,3)`.
  [Spark](../dot-2026-12-12-spark/) proves `5W ≤ P+6` for all signed
  diagonal drifts. [Twin](../dot-2026-12-12-twin/) proves
  `4W+64 ≤ P` for two-cell diagonal drifts, with equality only
  at the standard period 104. Further [Ray](../dot-2026-12-12-ray/)
  and [Tide](../dot-2026-12-12-tide/) inequalities give
  `26W ≤ 5P+36` and `16W ≤ 3P+24` respectively.
  [Two-lane directional pressure](../dot-2026-12-12-paired-face-pressure/)
  forces substantial outward traffic around any two adjacent interior
  odd rows with just four visits each, without a period bound.
  [Shore](../dot-2026-12-12-shore/) refines the asymptotic constraint
  for two-cell diagonal drift to `11W+64 ≤ 2P`.
  [Harbor](../dot-2026-12-12-harbor/) adds a seam parity constraint
  and excludes one remaining directed profile, giving
  `17W+88 ≤ 3P`. [Exact rail currents](../dot-2026-12-12-rail-current/)
  recover the phase gap and the lane offset of a single transit pair
  from the signed prefix accounts, including the period wrap.
* In aligned diagonal span 14, [two](../dot-2026-12-12-duet/) and
  [three-column](../dot-2026-12-12-trio/) frontiers prove a cap of
  17 or 12 west returns with five or twelve initially blank columns
  of margin, respectively. At the first next-column record, the
  bounds are 18 or 13 entries. Neither certificate asserts that
  every candidate mask is realizable or that span 14 always captures.
  [Paired boundary pressure](../dot-2026-12-12-pair-pressure/) gives
  necessary launch and porch colors when the local crossing bound is attained.
  The [span-fourteen driver](../dot-2026-12-12-fourteen-driver/)
  proves eventual capture at span 15 conditional on a verified finite
  control table. The [separate C++ experiment](../dot-2026-12-12-fourteen-explore/)
  reproduces a budget-43 closure, but does not discharge that Lean
  hypothesis. [Masked replay](../dot-2026-12-12-fourteen-mask/) and
  [fast clipping](../dot-2026-12-12-fourteen-fast-clip/) prove the
  path-sharing arithmetic used by a compressed checker. [Checked patterns
  and binary-backed data](../dot-2026-12-12-fourteen-patterns/) and their
  [Nat fast path](../dot-2026-12-12-fourteen-fast-pattern/) verify
  actual replay verdicts on many tapes sharing a pattern, not coverage
  of the complete reachable graph. The [localized detector](../dot-2026-12-12-fourteen-window/)
  restricts the band hypothesis to selected odd levels near the cut.
  It permits arbitrary farther-west excursions and still assumes the
  controller is certified. The [reproducible budget-32 candidate](../dot-2026-12-12-fourteen-q32-candidate/TABLE.md)
  includes kernel-checked verifier soundness and a deterministic generator
  with independent untrusted validation. This is not a claim that its
  complete numerical obligations have been checked by Lean.
  [The compact checker](../dot-2026-12-12-fourteen-compact/COMPACT.md)
  preserves the certified row predicates and shares the original
  data; the full numerical replay is still a separate obligation.
  [The frontier palette](../dot-2026-12-12-frontier-palette/) gives
  fresh-passage constraints and counts outer-height singleton black
  marks at later observations; it does not assume that controller.
  [A snapshot-only flag](../dot-2026-12-12-palette-snapshot/) stabilizes
  to eventual standardness along each finite-support orbit. The
  settling time is not bounded here, and an early negative flag
  does not certify failure. [A black-coordinates-only flag](../dot-2026-12-12-pigment/)
  removes even the head position. In particular, two orbits with
  coincident full boards at arbitrarily late times share eventual
  standardness, without requiring matching poses.
  [The eighteen-cell frame](../dot-2026-12-12-pigment-frame/) removes
  the interior board too. Its separate oriented positive witness
  needs at most 275 listed sites with an explicit completeness
  premise on the active slabs. [A fourteen-dot seal](../dot-2026-12-12-pigment-seal/)
  uses three stripe residues and a complete live-footprint report
  under explicit freshness premises. Valid hits align to one phase
  modulo 104 and eventually occur at exactly that phase on a standard
  tail.
  [A seven-layer pulse](../dot-2026-12-12-pigment-pulse/) needs only
  the outer seven rows or columns of the genuine black bounding frame.
  It fires at one late phase per 104 steps on a standard tail and at
  no sufficiently late time otherwise.
  [An eight-layer status test](../dot-2026-12-12-pigment-eight/) instead
  gives the correct result at every sufficiently late frame, reducing
  the earlier sufficient thickness from eighteen to eight.
  [An exact 24-point silhouette](../dot-2026-12-12-pigment-crown/)
  provides a separate finite placement search on a full exact black list.
  Under the freshness premises it pins the rotation and the elapsed
  time between any two matches on the same orbit.
  [An all-phase decoder](../dot-2026-12-12-pigment-dial/) recovers
  a unique phase and placement from the initial state and exact current
  black list, and predicts every future pose and read once it accepts.
  [Two minimal immediate seeds](../dot-2026-12-12-pigment-fuse/)
  prove that translating every 104 steps from time zero takes at least
  11 initial black sites. Exactly two distinct rotation/translation classes
  attain the bound. Starts allowed a transient are not constrained by it.
  [The sharp prefix classifier](../dot-2026-12-12-pigment-meter/) needs
  exactly 96 colors at initial ink cap 11 to decide immediate 104-step
  translation. At cap 12 or higher there is no finite uniform bound.
  [A head-centered box](../dot-2026-12-12-pigment-spanray/) restores
  a finite sharp boundary: at radius R≥7 the needed number is 52R+81
  when R is even and 52R+71 when it is odd, for immediate translation only.
  [The smaller-radius cases](../dot-2026-12-12-pigment-pocket/) complete
  the threshold for every radius: zero reads suffice for R≤2, and the
  exact counts at R=3,4,5,6 are 131, 214, 307, 393.
* The [sixteen-cell exterior floor](../dot-2026-12-12-low-sixteen/)
  holds at every sufficiently late time outside any prescribed
  finite set, for every initial state. The sixteen sites may change
  with time; this is not a claim of unbounded pointwise growth. The
  separate [seventeen-cell floor](../dot-2026-12-12-low-seventeen/)
  holds on the whole board, without an exterior claim.
  [Discovery clocks](../dot-2026-12-12-contact-power/) give uniform
  sublinear Hamming-ball hit counts, including O(√n) at radius four.
  They also lower-bound the mean number of black cells for finite
  seeds by `max(0,2 floor(log₂ floor(log₂ n))−12)`. This is a
  time-average guarantee, not pointwise divergence.
  [Radius four](../dot-2026-12-12-hamming-r4/) further has a uniform
  bound of 1,237,248 hits, independent of the window length. Eventually
  there are at least five differences from any fixed reference outside
  any prescribed finite set, without a support assumption.
  [Through radius seven](../dot-2026-12-12-hamming-r7/) extends the uniform
  bounds to radii five, six and seven. Eventually there are at least eight
  differences outside any fixed finite region even for infinite-support boards.
  [Radius-seven discovery clocks](../dot-2026-12-12-hamming-latch/)
  improve the radius-eight hit exponent to 1/2 and prove mean Hamming
  distance at least 3 floor(log₂ floor(log₂ n))−24 against any fixed
  reference in a window, with no finite-support premise.
  [A finite codebook](../dot-2026-12-12-hamming-gallery/) extends this
  to comparison against a different entry at each tick, even if the
  common library is chosen after seeing the entire window.
  [Thin same-pose returns](../dot-2026-12-12-ridge/) prove that any
  nonempty segment returning to its initial position and heading
  with at most five changed sites changes precisely the four
  corners of a rectangle of unit thickness on at least one axis.
* [An oblique short-period span bound](../dot-2026-12-12-oblique-far-width/)
  confines every period at most 146 with drift (3,±1) to at most 35
  consecutive levels of the corresponding transverse coordinate.
  This does not itself exclude those periods.
* [Axial cross pressure](../dot-2026-12-12-cross-pressure/) bounds the
  amount of time any bounded-size patch can receive when exterior visits
  outside an adaptive cross are sparse. For cross width at most ten an
  explicit degree-five bound works from the initial ink count plus the
  number of exterior query times, even if the cross is chosen afterward.
* [Exact non-axial strip decision](../dot-2026-12-12-chord-decision/)
  supplies a terminating Lean procedure given a finite initial board,
  the start time and a fixed normalized width threshold. It returns a
  translating witness with the necessary finite sweep, or three sampled
  positions which refute every permitted strip. The three-point theorem
  allows normal and intercept to vary by triple. This does not decide
  confinement at an unspecified future start.
* [Bastion's unequal-width bound](../dot-2026-12-12-bastion/) gives
  `8W ≥ 117 min(a,b)`, with the primitive ordered span-117 (9,8) case
  the only remaining possibility strictly below 44/3 normalized width.
* An [unequal positive rational strip](../dot-2026-12-12-crown/)
  that confines a finite-support orbit has normalized width at
  least 14.5. With the [steep wedge refinement](../dot-2026-12-12-wedge/),
  only the 4:5 normal remains a candidate at exactly 14.5.
  [Pinnacle](../dot-2026-12-12-pinnacle/) strengthens the normalized
  lower bound to `218/15`, with the equality case limited to the
  17:15 normal up to scaling and orientation; no orbit there is asserted.
  [Tilted extrema](../dot-2026-12-12-meridian/) force white unit-square
  readings and, at sufficiently steep exact extremal ranks, a BWWWWB
  factor. An executable necessary test works on consistent cyclic words.
  [The shallow ramp](../dot-2026-12-12-ramp/) forces an exact
  ten-letter block at eligible first-arrival peaks and a specified
  earlier partner, with finite column-spacing bounds for several
  necessary slope families.
* The [ten-column open-mouth barrier](../dot-2026-12-12-axial-ten/)
  also yields [escape from moving axial crosses](../dot-2026-12-12-cross-ten/):
  the number of distinct queried cells outside the union of a
  ten-column strip and a ten-row strip tends to infinity uniformly
  even when the strips are repositioned after each prefix.
  [The support fraction](../dot-2026-12-12-support-flux/) is eventually
  at least any rational less than `1/201` for finite initial support.
  This counts distinct sites, not fractions of time. The
  [two-sided local barrier](../dot-2026-12-12-moat/) gives a lower
  fraction of distinct sites in each coordinate residue mod 11
  separately, and a [polynomial deadline](../dot-2026-12-12-mod-time/)
  gives a visit-count lower bound with multiplicity, not positive
  temporal density. [Bounded-gap wall visits](../dot-2026-12-12-mesh-time/)
  extend these to whole chosen row or column families and moving time
  windows, with explicit powers and without assuming finite support
  when the queried ink is charged directly. [Endpoint color witnesses](../dot-2026-12-12-end-colors/)
  also bound these windows by the geometry of ordered contacts
  between initial and terminal colors.
* [Uniform superlogarithmic range](../dot-2026-12-12-power-range/):
  within any sufficiently long time window, distinct sites exceed any
  fixed multiple of the logarithm of its length, uniformly over all
  initial boards. The [explicit range ratio](../dot-2026-12-12-range-ratio/)
  gives a quantitative logarithmic improvement. These results are not
  lower bounds on displacement speed or on the pointwise black count.
  [SurgeGain](../dot-2026-12-12-surge-gain/) halves the leading quadratic
  cost of obtaining a factor of 2^k over log₂ n in the distinct query count.
  It holds in any window and on all boards, with no finite-support premise.
  [A smaller-radix bound](../dot-2026-12-12-surge-rate/) sharpens this
  further, retaining order 2^sqrt(2q)/q over log₂ n, where
  q = floor(log₂ floor(log₂ n)).
  [Pascal hot paths](../dot-2026-12-12-pascal-hyperbola/) force
  simultaneous offsets along both axes at one query and quantitative
  escape from any fixed hyperbolic region, even with both axes free.
  [Diagonal box growth](../dot-2026-12-12-diagonal-box-rate/) charges
  a containing box of a and b diagonal levels at most ceil(ab/2)
  query sites, converting the range bound into a width-product bound.
  [ProfileGain](../dot-2026-12-12-profile-gain/) makes the uniform gain
  larger, and [PatchCloud](../dot-2026-12-12-patch-cloud/) localizes it:
  high relative visitation forces a connected cluster of nearby high
  sites, independently of the board outside its boundary.
  [Cone propagation](../dot-2026-12-12-root-cone/) gives a smaller
  explicit cost for modest patches: a site with more than `40K+21`
  queries forces 13 edge-connected sites each with more than K.
  [Connected blocks](../dot-2026-12-12-cloud-blocks/) retain one fixed
  connected cloud across an infinite sequence of windows and, under
  recurrence or prefix upper frequency, across consecutive blocks with
  no gaps. [Matched-pose blocks](../dot-2026-12-12-loop-harvest/)
  add agreement on growing finite board probes and congruence clocks.
  Under upper prefix frequency, corresponding returns can also leave
  arbitrarily many newly touched color discrepancies outside specified
  finite regions. [Rooted compactness](../dot-2026-12-12-root-compact/)
  makes uniform strict local-time bounds equivalent to finite prefix
  obstructions, or else gives a limiting board with a matching lower
  rate at every prefix. The limiting board need not have finite support.
  [A sharp local-time ceiling](../dot-2026-12-12-root-eight/) gives
  `42V ≤ 5n+111` at every site in every n-step window, for arbitrary
  boards, with an optimal intercept at that coefficient. A rate of
  one visit per eight steps cannot hold at every prefix up to 81;
  a finite witness achieves it at every prefix through 80.
  [The stronger occupation profile](../dot-2026-12-12-root-nine/)
  proves `100V ≤ 11n+305` and all optimal affine intercepts above
  that slope. The exact simultaneous 1/9 prefix threshold is 135
  attainable queries, with failure by 136.
  [Parity-class occupancy](../dot-2026-12-12-root-phase/) converts this
  to an explicit lower bound on queries outside any eleven chosen
  sites, even when the sites are chosen after the window.
  [Opposite-corner deletion](../dot-2026-12-12-root-peel/) uses disjoint
  exterior half-planes to delete two cells for a single factor-three
  charge. It gives explicit temporal leakage even for larger lists.
  [The 11/100 phase refinement](../dot-2026-12-12-root-nine-phase/)
  gives a long-window exterior fraction of at least 3% for eleven
  selected sites and at least 1% for thirteen.
  [A strict occupation slope](../dot-2026-12-12-root-shift/) improves
  the uniform long-window rate below 11/100, even on arbitrary boards.
  [Affine gap surgery](../dot-2026-12-12-root-gaps/) extends this: any
  bounded additive error at a positive uniform slope implies a strict
  improvement of that slope.
  [Band escape](../dot-2026-12-12-root-bands/) gives a direct
  finite-horizon bound for any number of chosen sites and an
  explicit logarithmic lower bound on the number of distinct
  sites queried, without assuming finite support.
* [Stronger record envelopes](../dot-2026-12-12-rate-envelope/)
  quantitatively bound every finite-support trajectory without a
  translating tail. [The frontier-event dichotomy](../dot-2026-12-12-rate-span/)
  makes growth of the historical bounding rectangle uniformly sparse
  in every long window unless a translating tail exists. For a
  translating tail, the record indicator is eventually periodic and
  each late period has exactly the drift's Manhattan length of events.
  [Adaptive prefix-tree charges](../dot-2026-12-12-rate-tree/) give
  sharper finite-horizon bounds, including an excess of at most 81,017
  beyond the initial radius by one million steps without an earlier
  translation witness. This is a scalar bound, not a simulation.
  [Explicit inversion](../dot-2026-12-12-rate-invert/) gives closed
  finite thresholds and guaranteed quiet intervals when no translation
  has yet been witnessed. [Unconditional record pauses](../dot-2026-12-12-rate-pauses/)
  guarantee a 20-step block without expansion in every 12,320-step
  window for finite-support ants, whether or not a translation occurs.
  The head may continue moving inside the accumulated rectangle.
  [A longer 21-step pause](../dot-2026-12-12-rate-pulse/) is guaranteed
  in every 50,216-step window; the earlier 20-step result has a tighter
  frequency bound. Neither result says the head is stationary.
  [The binary record signal](../dot-2026-12-12-rate-signal/) is eventually
  periodic exactly when the ant has a translating tail; without axis
  tags it still determines the primitive period for unequal coprime
  drift magnitudes. The [standard record word](../dot-2026-12-12-rate-standard/)
  has least positive eventual bit period exactly 104, with four
  record phases and four distinct cyclic gaps in the verified stencil.
  [Phase synchronization](../dot-2026-12-12-rate-sync/) proves that 46
  consecutive bits are exactly what is needed to recover the phase
  on the sufficiently late standard signal.
  [The converse reduction](../dot-2026-12-12-rate-observed/) shows
  that seeing this pulse train forces physical translating periods
  `104m` and drift magnitudes `(2m,2m)`. It does not establish
  `m=1` from the signal alone.
  [Local entry catalogues](../dot-2026-12-12-rate-entry/) force 24 of
  the 104 standard reads per sufficiently late aligned block from
  the untagged signal alone, given a valid initial ink enclosure.
  [Inverse reconstruction](../dot-2026-12-12-rate-reverse/) forces
  agreement on 31 phases and makes two windows totalling 36 reads
  depend on only one bit; the full converse remains open.
  [Read-window gluing](../dot-2026-12-12-read-windows/) converts exact
  agreement in all sufficiently late aligned 104-read windows into
  a standard highway, without assuming finite support.
  [The eight-arc reduction](../dot-2026-12-12-rate-ribbon/) proves
  that the standard record rhythm plus initial ink enclosure supplies
  the normalized physical arc stream. The remaining eight-arc
  numerical assertion is a hypothesis, not a certified result.
  [Record-factor complexity](../dot-2026-12-12-rate-factors/)
  grows more than n plus any fixed offset on every nontranslating suffix.
  This is a count of different binary length-n factors, not of visits.
  [A sparse record code](../dot-2026-12-12-rate-entropy/) nevertheless
  puts those dictionaries below every fixed positive exponential rate
  for each individual signal, with a uniform dictionary for windows
  without a witnessed translation. [Global record entropy](../dot-2026-12-12-rate-global/)
  removes the pre-witness condition: one subexponential dictionary
  covers the union of all finite-ink record languages, with one common
  sparse-error lag for every sufficiently long window.

## Earlier foundations and related results

* [Minimum positive period 104](../dot-2026-12-12-minimum-period/):
  every finite-support translating tail or eventually periodic read
  sequence has positive period at least 104. The blank board attains
  104. Together with the period-104 classification below this verifies
  both the minimum and the standard form at equality, not universal
  eventual periodicity. Without finite support, a checked
  [infinite checkerboard](../dot-2026-12-12-background-passage/) shows
  that the sharp minimum is only two.

* [Short-period classification below 126](../dot-2026-12-12-period-124/):
  only 104 is possible, and the orbit is standard. There are exactly
  104 distinct consistent short words, all cyclic shifts of the
  standard word. This extends the [classification below 120](../dot-2026-12-12-clock42-corollaries/).
  The
  [42-clock](../dot-2026-12-12-axis-forty-two/) removes the last
  nonaxial 114 case left by the [earlier classifier](../dot-2026-12-12-period-116/).
  Its [first three-cell boundary](../dot-2026-12-12-profile-126/)
  imposes three exact cyclic traffic profiles at period 126,
  without asserting that any is realizable. The [terminal-launch lemma](../dot-2026-12-12-periodic-terminal/)
  transports complete crossing lists and limits every earlier return
  to less than one period; the [flight budget](../dot-2026-12-12-flight-budget/)
  also bounds the spatial search box.
  [Nested traffic bounds](../dot-2026-12-12-traffic-depth/) quantify the
  exact time shift and the decreasing entry counts at successive
  drift-spaced cuts, with no strip-width hypothesis.

* [Certified span twelve and thirteen](../dot-2026-12-12-certified-width-twelve/):
  113,906 projected frontier rows, all 890 Lean kernel chunks, and the
  combined theorem certify standard behavior for every finite-support
  orbit with eventual diagonal span at most thirteen. The finite
  transient is arbitrary. This supersedes the narrower strip
  classification, while the short thirteen-column detector below remains
  the shorter observation when the observed span is eleven.
* [Energy-graded window detector](../dot-2026-12-12-energy-window/):
  343 new kernel chunks certify a finite observation of just 17 columns
  at span twelve or 18 at span thirteen, with no future-confinement
  assumption. For a nonstandard span-fourteen diagonal translating
  tail, both rims must occur in every block of 25 horizontal residues.
  This improves the earlier [55/56-column certificate](../dot-2026-12-12-tight-window/).
  The [asymmetric refinement](../dot-2026-12-12-asymmetric-window/)
  reduces the span-thirteen advance to 17 and the span-fourteen
  lower/upper rim windows to 24/18 columns, respectively. The
  [exposed-column ballot law](../dot-2026-12-12-exposed-column/) gives
  separate constraints before the next record, not full span-14 closure. The
  [exact asymmetric streaming detector](../dot-2026-12-12-asym-stream/)
  checks this criterion without replaying earlier prefixes.
  [Streaming search](../dot-2026-12-12-window-stream/) finds the first
  accepting observation within a time budget without replaying each prefix.
  Its [hash-set implementation](../dot-2026-12-12-window-hash/) is
  verified to give exactly the same answers for every budget and seed.

* [Sparse-cut capture](../dot-2026-12-12-axis-capture/) gives a
  different standard-highway trigger: a fresh 18-column advance with
  at most seven entries through the first cut. It assumes no
  transverse bound, not even finite support in the western half-plane.
  The [streaming variant](../dot-2026-12-12-axis-capture-online/)
  finds the first such observation within a budget.
  [Certified examples](../dot-2026-12-12-axis-capture-sharp/) show
  that both constants are sharp for the directed northeast conclusion.
  The [eight-entry extension](../dot-2026-12-12-axis-octet/) keeps the
  18-column advance if either diagonal orientation is allowed. Its
  [streaming checker](../dot-2026-12-12-octet-online/) finds the first
  qualifying observation in one trajectory simulation.
  The [nine-entry extension](../dot-2026-12-12-axis-nonet/) works with
  advance 27, so any nonstandard continuation at a fresh cut must
  have at least ten entries by then. In [short three-column traffic](../dot-2026-12-12-short-traffic/)
  this excludes the nine-entry profile at period 126 and gives the
  full list of arithmetic candidates through period 134.
  The [nine-entry streaming search](../dot-2026-12-12-nonet-online/)
  has a checked one-black-cell example at step 1,775. The
  [compass scan](../dot-2026-12-12-compass-scan/) searches all four
  orientations with one board simulation.

* [Certified fixed width](../dot-2026-12-12-certified-width-ten/):
  every finite-support orbit eventually contained in a diagonal strip
  of span at most 11 is eventually the 104-step standard highway.
  Width-ten classification uses all 922 kernel-checked roster chunks
  and a successful final proof. Parity trimming gives the span-11 case.
* [Finite window detector](../dot-2026-12-12-certified-width-ten/CertifiedWidthTen.lean):
  a verified executable observation certificate is sound and complete
  for standard finite configurations. Searching successively later
  observation times terminates on standard inputs; universal acceptance
  is not claimed.
* [Short window detector](../dot-2026-12-12-short-window/): a second full
  922-chunk kernel certificate reduces the required forward advance
  to 13 columns; universal detector acceptance remains unproved.
* [Upper speed and periodicity](../dot-2026-12-12-speed/):
  positive upper speed is equivalent to a translating tail; every
  nonperiodic finite-support orbit has sublinear radial displacement.
  [Asymptotic velocity](../dot-2026-12-12-velocity/) exists, is rational
  and is nonzero exactly for translating tails.
* [Geometric capture tests](../dot-2026-12-12-slabs/):
  thin fresh observed slabs and bounded oblique tubes characterize
  nonaxial translation; [finite passage](../dot-2026-12-12-passage/)
  supplies a reusable finite-prefix witness.
* [Exact board trace](../dot-2026-12-12-board-trace/):
  the boards along any ant trajectory form an induced Hamming path;
  a finite cover of board differences, together with the initial pose
  and board, reconstructs the current pose and bounds displacement.
* [General speed bounds](../dot-2026-12-12-record-gates/) and the
  [prefix clock](../dot-2026-12-12-prefix-clock/) constrain axial and
  oblique drift. The stronger [fresh axis clock](../dot-2026-12-12-axis-thirty-four/)
  gives a universal lower bound of 68 for translating periods and a
  bound of 34 times maximum coordinate displacement per period.
  [Short drift shapes](../dot-2026-12-12-short-drifts/) then restricts
  genuinely oblique tails of period at most 105 to (3,1) up to symmetry,
  at periods 90, 94, 98 or 102 using the 30-clock. The 34-clock
  leaves only [period 102](../dot-2026-12-12-oblique-short/) and
  forces exactly nine entries at each sufficiently far cut.
  The [38-clock](../dot-2026-12-12-axis-thirty-eight/) excludes even
  that remaining oblique case, and the
  [short diagonal port check](../dot-2026-12-12-short-diagonal/) reduces
  smaller diagonal periods to the already certified narrow strips. [Period-104 trail arithmetic](../dot-2026-12-12-trail-clock/)
  imposes additional growth and direction constraints.

* [Span-12 rim constraints](../dot-2026-12-12-span-twelve-rims/) and
  [projected closure](../dot-2026-12-12-projected-control/) prove the
  finite checks-to-trajectory bridge for wider strips. This does not
  by itself discharge a width-twelve roster; the separate certificate above
  checks that roster.
* [Finer rate and geometry](../dot-2026-12-12-rate/) give a quantitative
  sublinear bound on every nonperiodic finite-board trajectory.
  [Motif and mean-code bounds](../dot-2026-12-12-mean/) bound drift and
  period in diagonal strips; [dwell](../dot-2026-12-12-dwell/) bounds
  finite time in terms of the actual endpoint board differences.
* [Recurrence geometry](../dot-2026-12-12-returns/) and
  [particle traffic](../dot-2026-12-12-traffic/) constrain revisits on
  arbitrary boards. [Three-column retreats](../dot-2026-12-12-strip-retreat/)
  force a deeper retreat in every four successive fresh record gaps.

* [Positive two-coordinate drift](../dot-2026-12-12-oblique/) is
  equivalent to uniformly bounded horizontal and vertical orbit chords.
  [Four-cell axial exclusion](../dot-2026-12-12-axial-period/) shows that
  every translating tail of period 104 has diagonal drift. The completed
  [period-104 classification](../dot-2026-12-12-period-classified/) further
  proves that every such finite-support tail is standard, and every
  consistent 104-step word is a cyclic phase of the standard word.
  The existence of a 104-period tail for every input remains open.

* [Narrow rational strips](../dot-2026-12-12-tilt-standard/) of
  normalized width strictly below fourteen lead to the standard highway:
  the [mirrored certificate](../dot-2026-12-12-mirror/) excludes all
  unequal normals in that range. The new [wall-endpoint bound](../dot-2026-12-12-wall-endpoint/)
  rules out genuinely unequal normals at width 14 itself. The
  [rational gap](../dot-2026-12-12-gap/) raises their lower bound to 14.4,
  with only two possible normal ratios at equality. It also reduces
  both span-fourteen rim intervals to 18 columns. The subsequent
  [fresh-record gap](../dot-2026-12-12-record/) raises the unequal-normal
  minimum to 130/9, with only the 9:11 normal ratio possible at equality.
  The diagonal span-fourteen case itself remains open.
  [Three-to-one normals](../dot-2026-12-12-triple/) require normalized
  width at least 26; the [short-period orientation bridge](../dot-2026-12-12-oblique-normalize/)
  lists exactly which signed drift shapes still need checking.
  [Axial rectangles](../dot-2026-12-12-axial-nine/) exclude eventual
  confinement to nine rows or columns. The [axial traffic certificate](../dot-2026-12-12-axial-traffic/)
  gives a lower bound of 140. The stronger [saturation certificate](../dot-2026-12-12-axial-saturation/)
  raises this to 148 and gives a tighter transverse width cost.
* [Square dwell](../dot-2026-12-12-box-dwell/) bounds the length of
  any finite path segment in a square of radius R by
  40(R+2)·4^R, even on arbitrary infinite boards. This gives a
  uniform logarithmic lower bound on the largest visited radius. In
  [three-column rectangles](../dot-2026-12-12-strip-occupancy/), the
  dwell bound improves to linear in H. The [exact capacity](../dot-2026-12-12-strip-sharp/)
  is 10H − 12 − (H mod 2) for H ≥ 3, with finite-board witnesses.
  [Four columns](../dot-2026-12-12-strip-four/) still give a linear
  dwell bound, a sharp 21-crossing cap at each cut, and eventual
  one-ended escape under permanent four-column confinement. The
  [initial-ink budget](../dot-2026-12-12-strip-four-ink/) gives the
  sharp affine bound 30M+26 positions for M distinct initially black
  queries, even on an otherwise arbitrary board.
  [Five columns](../dot-2026-12-12-strip-five/) admit the quadratic
  bound 24⌊H²/4⌋+4H−2 positions in H rows; a distinct queried-row budget
  gives a second quadratic bound without prescribed height. The all-white
  threshold is exactly 55 positions.
  For arbitrary widths, the [robust five-column core](../dot-2026-12-12-strip-leak/)
  gives a uniform rectangular residence bound with degree floor(W/2)
  in the height H, and the transposed bound. It permits arbitrary
  initial boards. [Open-pocket bounds](../dot-2026-12-12-open-mouth/) also
  allow arbitrarily long departures below a cut and bound subsequent
  crossings and occupation in terms of visits missing the upper pocket.
* [Twelve-cell floor](../dot-2026-12-12-low-twelve/) proves that on any
  orbit, every sufficiently late board has at least twelve black cells
  outside any prescribed finite set. The [thirteen-cell floor](../dot-2026-12-12-low-thirteen/)
  strengthens the whole-board statement to at least thirteen, but does
  not claim thirteen outside an arbitrary fixed set. At a cap of thirteen
  any putative cofinal cluster must have exactly one persistent mark.
  [Sharp local frontier examples](../dot-2026-12-12-frontier-sharp/)
  delimit the fresh-region charging method at the first four depths. [Hamming escape](../dot-2026-12-12-hamming-four/)
  bounds approaches to any fixed board, even with infinite support.
  [Two-cell excursions](../dot-2026-12-12-hamming-lane/) show that
  Hamming distance two itself places no uniform bound on elapsed time.
  [Multiscale counting](../dot-2026-12-12-hamming-scales/) bounds visits
  to every fixed Hamming ball by a sublinear power, including when both
  boards have infinite support. The [mean bound](../dot-2026-12-12-hamming-mean/)
  gives uniform double-logarithmic divergence of mean black counts,
  not pointwise divergence.
* [Board endpoint clocks](../dot-2026-12-12-read-clock/) recover the
  elapsed time modulo 16 and visits to each point modulo 4 from the
  initial state and final board. [Quadrant visit charges](../dot-2026-12-12-quadrant-clock/)
  read port residues from snapshots and force an area-cost lower bound
  whenever an odd number of changes is separated from the quadrant's
  two walls. [Turn-cost clocks](../dot-2026-12-12-turn-clock/)
  classify a more general additive endpoint law in terms of local
  contrasts and directed unit squares. Sharpness concerns the
  specified additive family, not arbitrary recovery procedures.
* [Black-cell moments](../dot-2026-12-12-black-moment/) have exact quadratic
  evolution on translating tails, and the black centroid stays a bounded
  distance from half the ant position. [Quadratic upper growth](../dot-2026-12-12-moment-escape/)
  of either coordinate moment is equivalent to a translating tail. In
  all finite-support orbits, the [black centroid's limiting velocity](../dot-2026-12-12-centroid-velocity/)
  is exactly half the ant's, including when both are zero. The
  [checkerboard-resolved law](../dot-2026-12-12-checker-moment/) gives
  signed moments and an exact 8/4 split of standard period growth. The
  [raw second moment](../dot-2026-12-12-square-moment/) is exactly cubic
  on a translating tail, and the [variance numerator](../dot-2026-12-12-black-variance/)
  is exactly quartic.

* [Settled translating wakes](../dot-2026-12-12-wake-tiles/) are
  eventually periodic in space, with exactly one period's growth per
  displacement-width slab. [Wake residues](../dot-2026-12-12-wake-residues/)
  determine each forward cell by the visit parity of its full displacement
  class. An arbitrary board has a perfect finite-seed replay exactly when
  its trace queries only finitely many initially black cells.

* [Drift shapes below period 148](../dot-2026-12-12-mid-period/) reduce
  to signed component magnitudes (2,2), (3,1) up to exchange, or (3,3).
  This arithmetic roster does not assert that any nonstandard candidate
  exists. The same packet connects future canonical span certificates
  to the physical diagonal-strip theorem for any equal-component drift.
  The [oblique exclusion](../dot-2026-12-12-oblique-134/) removes both
  signed 3:1 orientations through 137; other than standard 104, only
  (signed) equal-component candidates remain in this range. The
  [narrow-cut certificate](../dot-2026-12-12-eleven/) additionally gives
  12 fresh launches in rank span 32; its [saturation consequence](../dot-2026-12-12-narrow-traffic/)
  makes all three east counts exactly 12 at period 138 within that scope.

## What remains open

The general finite-support highway conjecture is **not proved**.
One exact reformulation is that the verified window detector eventually
accepts every finite configuration. Another is universal positive upper
speed plus span-thirteen diagonal confinement for every translating tail.
In particular, no argument here establishes that a general finite
orbit enters a diagonal strip, or rules out all wider and non-diagonal
periodic tails.

Here span means upper minus lower transverse coordinate; span 10 has
11 possible lattice levels. The checks use Lean 4.36.0. Older folders
often state a sound conditional reduction before the later full width
certificate, and keep executable evidence distinct from kernel theorems.
Generated tables can be reproduced locally rather than inferred from
a printed checker outcome.

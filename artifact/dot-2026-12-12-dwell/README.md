# Arbitrary-board strip dwell and endpoint Hamming distance

These are **finite-time**, not periodic, estimates. Fix an arbitrary
initial state and a segment of N steps, including both endpoint
positions. Suppose that throughout the segment

    B ≤ x+y ≤ B+2q.

There is no restriction on the initial board and no bound on what may
happen before or after the segment. Write

    a(0..4) = 1, 3, 5, 7, 13
    a(n+5) = 3a(n+3) + 2a(n)
    A(q) = ∑_{0≤k<q} a(k)
    D(q) = ∑_{0≤k<q} A(k+1).

The namespace is `LangtonsAnt.S120.Dwell`. The two principal conclusions
are:

* **Endpoint difference.** If M is the Hamming distance of the two
  endpoint boards, `changes_lower` proves

      N + 7q ≤ 2(M+12) A(q).

  The finite list `changes s N` is duplicate-free and contains exactly
  the cells where the two boards differ. It does not count a cell that
  changed during the segment but has returned to its original colour.
  The stronger `hamming_bound` only needs a cover of the changes which
  consume a credit. `hamming_growth` gives the rational upper bound
  N + 7q ≤ 4(M+12)((11/6)^q − 1), with denominators cleared.
* **Dwell time.** If on each layer at most R cells lose a credit,
  `segment_bound` proves

      N + 7q ≤ 4R D(q) + 24 A(q).

  In particular this holds if the x coordinates of the N departure
  sites fit in R consecutive columns. The rectangular form
  `rectangle_dwell` takes any span W and uses q = ⌈W/2⌉.
  `forced_exit` bounds the time to leave any such column interval
  when the strip confinement persists. This is a lower bound on
  **range**, not a signed speed theorem. The function `cap q R`
  is the resulting upper bound on N. `cap_growth` proves
  cap + (2R+13)q ≤ (48/5)(2R+6)((11/6)^q − 1).

For comparison, let N ≤ c·M + b and N ≤ d·R + b denote these estimates.

| span | c | d | b |
|---:|---:|---:|---:|
| 8 | 32 | 120 | 356 |
| 10 | 58 | 236 | 661 |
| 12 | 104 | 444 | 1206 |
| 14 | 194 | 832 | 2279 |
| 16 | 352 | 1536 | 4168 |
| 18 | 650 | 2836 | 7737 |
| 20 | 1176 | 5188 | 14042 |
| 22 | 2162 | 9512 | 25867 |
| 24 | 3920 | 17352 | 46956 |

In particular, `changes_twelve` and `cap_six` check the span-12
coefficients in Lean. The numerical coincidence c=104 at span 12
does not imply a period or any sort of rigidity.

### New paint for a finite seed

For finite initial support, `finite_paint` gives a single constant c
such that for every confined prefix

    N + 7q ≤ 2(H(N)+c) A(q),

where H(N) is the number of initially white, currently black sites of
horizontal arrival parity. The list `newHorizontal s N` is duplicate-free
and has exactly these members. More precisely `paint_lower` allows
c = 12 plus the number of initially black sites of vertical arrival
parity. Thus on any fixed strip the number of new black sites of the
specified parity is bounded below linearly at every time, not just
along a subsequence.

## Argument

1. `DwellReturn` and `DwellHistory` make a reversible 13-sign history
   at every state, including time zero. A first return flips the read
   colour on an actual path. The existing checked motif trie therefore
   applies, without cyclic closure or periodicity.
2. `DwellAccount` and `DwellSize` telescope the motif potential
   inequality with the two endpoint terms left in place. At depth k
   the magnitude of either endpoint term is at most 3a(k)−1.
3. At any fixed cell, a projected bend has a fixed read colour by
   axis parity: black for vertical arrival, white for horizontal.
   Count one credit when the cell has this colour. A bend consumes a
   credit, a straight phase restores it. `DwellCredit` and `DwellLedger`
   show that the signed income with **any** fixed site prices is the
   exact difference of the two endpoint ledgers on the finite
   duplicate-free footprint.
4. `DwellLayer` and `DwellTraffic` sum prices a(k−j) over layers
   at depth j ≤ k. On each side the inward flux at depth k is bounded
   by R·A(k+1) + 6a(k) − 2. In `DwellPair`, the two opposite paying
   half-strips at depth k < q are disjoint. They can share a single
   budget: combined flux is at most (M+12)a(k) − 4.
5. `DwellSegment` counts all steps toward the centre by summing these
   inward fluxes. Twice this number is N plus the initial distance
   from the centre minus the final distance. The latter costs at most
   q, leaving the net 7q correction.

No claim is made that an arbitrary finite seed stays in a strip.
The input strip in these theorems may also be chosen after observing
a particular finite prefix.

## Reproduction

Run `bash artifact/dot-2026-12-12-dwell/check.sh` with Lean 4.36.0.
The script builds only `+DiagonalMultipleLanes` in the main project,
then checks S120–122, the required incidence and motif modules, and
every file here in a temporary directory. It compares the 25 axiom
reports against `axioms.txt`. All reported dependencies are subsets
of propext, Classical.choice and Quot.sound. In this directory run
`sha256sum -c SHA256SUMS.txt` to verify package integrity.

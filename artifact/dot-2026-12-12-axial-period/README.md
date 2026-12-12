# Period 104 forces diagonal drift

The seven Lean modules use RecordThirtyFive plus RootTail and their
transitive dependencies. They are checked with Lean 4.36.0, -j1, -M1460
and warnings as errors. The axiom audit covers all 63 named theorems.

## Results (namespace LangtonsAnt)

* HighwayFrom.four_axial_lower and ConsistentWord.four_axial_lower:
  a translation by four cells along one axis requires at least 108 steps.
* HighwayFrom.short_multiple_eight: on finite-support boards, any positive
  period divisible by eight and at most 105 has drift (±2,±2).
* HighwayFrom.period104_diagonal and ConsistentWord.period104_diagonal:
  period 104 alone forces this diagonal drift; no direction, growth,
  strip, phase or minimality assumption.
* HighwayFrom.period104_reads_iff and ConsistentWord.period104_least:
  the least positive read period is exactly 104. On such a tail, the
  eventual read periods are precisely all multiples of 104.
* highwayFrom_iff_reads: on ANY board and from the same time, periodic
  reads are equivalent to a translating pose. A net nontrivial rotation
  would make the fourth iterate a zero translation, contradicting escape.
* period104_iff_translates and period104_iff_reads drop all drift and
  pose hypotheses, respectively, from the target Period104Conjecture.

These are necessary conditions or equivalences, not existence of a tail
for every finite-support initial state, or uniqueness of the word.

## Axial exclusion

Rotate the drift to (4,0). At distant first arrivals in successive
columns, let t_i denote arrival time. We have t_(i+4) = t_i + P.
The corrected clock 2x minus the horizontal-heading bit advances by one
per step except at west moves, where it drops by three. In one period
there are (P−8)/4 ≤ 24 west moves. Split these by departure column mod 4.
At a fixed frontier column, even in two full periods, at most one of any
pair of corresponding steps can start on it. Thus either one launch has
at most five exits to the west, or all residues have six. In the latter
case choose a rotation maximizing t_i−26i so the next three columns
are first reached within 26, 52 and 78 more steps.

Move the selected record to (0,0). The half-plane x≥0 is white.
Two ant steps make one diagonal move between horizontal headings. Track
this half-plane only. For any westward exit, an excursion returning
from x=−1 to x=0 has odd vertical displacement and costs at least its
absolute value in pairs. Enumerate all those signed possibilities, leaving
the tracked cells untouched during the excursion. The two successive
targets (4,0) and (8,0) are first hits in their respective columns, each
within 52 pairs from the previous target. Keep the entire tracked board
and departure count across the first target; reset time only. This
relaxation admits more paths than the true system. None survive.

## Check and regenerate

Run bash check.sh. It builds the prerequisite record artifacts and the seven modules in an isolated directory.
The longest file (AxialTree.lean) took 10 minutes on the original machine.
Its partitions need no external data. Every leaf checks every continuation
using decide +kernel; the internal nodes ensure complete coverage.
The optional untrusted generator is reproducible via
python3 gen_axial.py > AxialTree.lean. It reports:

    easy: 832119 launches, 799840 pairs, 244 first hits, 1394 leaves
    early: 43663 launches, 85364 pairs, 126 first hits, 125 leaves

The generator is not needed to verify any theorem.

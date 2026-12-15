# No displacement component of three below period 150

For any translating tail from a finite-support board, **if either
absolute displacement coordinate is 3, its period is at least 150.**
In particular every period below 150 has both absolute coordinates
at most 2. The same conclusions hold for consistent periodic words.
There is no strip, transverse drift or primitivity hypothesis.

This result does not exclude smaller components or classify all short
orbits. The period need not be primitive.

## Proof

Rotate and discard the finite prefix to get displacement (3,y). Dawn
already gives P ≥ 138. For P < 150 the 42-clock bounds |y| by 3.
The exact sum of the phase counts on three consecutive far east cuts
is (P+6)/4, leaving P in {138, 142, 146} and a sum at most 38.

Write A, B, C for the phase counts at X, X+1, X+2. The 42-clock
transfer gives A ≥ 11 or A+C ≥ 22, and its cyclic rotations. We can
therefore choose X satisfying all the following simultaneously:

    A ≤ 12,    B ≤ 16,    2A+C ≤ 38,    3A+B ≤ 49,    A+B+C ≤ 38.

For a launch at X, the same launch translated one period later will
cross X+3. Until then at most 11 east entries at X+3 are possible.
A return west of X reserves one further entry at each of the four
cuts, using the translated return for X+3. `HaloBounds` proves these
reservations for the physical orbit. `HaloCredits` proves the five
inequalities can be tested simultaneously in a packed register.

During a flight we keep three masks: active ink now, the ink it had
at launch, and sites read during the flight. Passive cards represent
untouched pieces from previous launches. On first contact, the card
merges into both ink masks without overlapping active ink or prior
reads; its launch cost and three lower bounds on east traffic are added
to the active account. Upon returning west, we re-pack the active
piece as one passive card with valid charges. The exact source board
and charge invariant is maintained even though only a subset of the
cards has been materialized.

Once all twelve launch costs are active, there can be no further
passive ink. The deterministic flight pairs a horizontal arrival
with the following vertical one. `HaloMotion` and `HaloLane` relate
both encodings of the fast step to the physical turn, including the
one-step alignment for vertical headings and the charge update.

At elapsed times 138, 142 and 146 a true translated pose would have
heading east and offset (3,y), with the entire eastern board equal to
the translated launch board by `far_mirror`. Eight candidate probes
suffice to exhibit one known source/target disagreement at every such
pose that needs testing. While passive pieces may remain, both sites
must first be certified free of passive ink. Hence a physical launch
returns west *strictly before* its shifted image. Iterating would force
a thirteenth entry at the selected cut, contradicting A ≤ 12.

## Certificate

The untrusted `make_halo.py` proposes 29,203 passive cards and 1,179
early contact sites. The checker handles ordinary contacts directly.
Contacts that first reach cost seven or more are split off into
independent grid checks. For previous cost c ∈ {1,…,6}, added cost k
ranges from 7−c to 12−c. Each of these 36 grids indexes all pairs of
site and card buckets. `HaloContacts` proves that every genuine
contact either occurs inline or is checked at its grid index; the
early checker must verify each relevant site is actually enrolled.
The generator cannot silently omit an early site or physical card.

The grids are partitioned into 1,215 segments in 304 modules.
The aggregate proof joins the adjacent intervals without gaps and
combines them with the prefix proof. The prefix and all segment
checks use `decide +kernel`: no external execution, hash comparison,
or native decision procedure is used as a proof.

## Replay and API

Use Lean 4.36.0, Python 3 and `bash check.sh <LEAN_PATH>`. Supply
absolute, colon-separated directories with precompiled `DawnCertified`
from `dot-2026-12-12-dawn` and all its transitive dependencies, including
`EightMachine`, `EightStore` and `LangtonsAnt`. Do not include Halo
products in that path. The script works in a clean temporary directory,
regenerates and matches all 318 Lean source hashes, compiles serially
with warnings as errors and compares the axiom reports.

Import `HaloCertified`. In namespace `LangtonsAnt`:

* `HighwayFrom.three_axis_lower_150 h hf hv` and
  `ConsistentWord.three_axis_lower_150 h hv` give `150 ≤ P`.
* `HighwayFrom.short_linf_two_150 h hf hP` and
  `ConsistentWord.short_linf_two_150 h hP` give the L-infinity bound 2.

Here `hf` is finite initial support, `hv` is the disjunction of the
two absolute coordinate equalities to 3, and `hP` is `P < 150`.

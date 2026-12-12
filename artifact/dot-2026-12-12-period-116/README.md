# A shared two-ended check for diagonal periods through 116

`LangtonsAnt.RankPorts.bounded_layerWidth_le_thirteen` in BandSpan.lean
proves that any consistent word with P ≤ 116 and drift (2,−2) has
layer width at most 13. This is a statement about candidate translating
words. It is not a claim of eventual capture of a general orbit.

## Consequences for finite-support tails

For any positive translating period **P ≤ 116**, either **P = 104**
and the orbit is standard, or **P = 114** with both drift coordinates
nonzero and one of absolute value three. Thus no nonstandard finite
orbit can have a translating period below 114. The same period list
applies to eventually periodic read sequences and consistent words.

The P=114 exception is a necessary-condition case, not a witness. The
separate interface `Clock42` shows that a global 42-clock would exclude
it and prove a lower bound of 120 for nonstandard translating tails.
That stronger clock is **not** assumed in the unconditional classification
above and is not proved by this packet.

## Padded clocks

The period is a positive multiple of four. A horizon H is a multiple
of four with P ≤ H ≤ 124. For a phase k on the wall opposite a scan, use

    C(i) = i + (if k ≤ i then H−P else 0) − H floor(x(i)/2).

Thus ranks are unchanged: a difference of lifts dominates the time
within a period, and within one lift retiming is strictly increasing.
Clocks in a lane are still separated by at least four. All adjacent
offsets are those for H except along the incoming edge to k. As long
as only a proper prefix of the strip is exposed, that edge is unused.

RankedHorizon generalizes projection of the packed difference matrices
to any permitted H. The updated Padded* modules use a parameter H and
continue to export the original short-period theorem at H = 104. The
two old seven-cut leaf files and their generator need no change.

## Two budgets and a shortfall

Assume span at least 14. The seven cuts nearest one end and the seven
nearest the other end do not overlap. The sum of their crossing charges
cannot exceed P/2 ≤ 58. Thus either the top seven cost ≤ 28 or the
bottom seven cost ≤ 29. Below, H = 116. The true two parity budgets
P/4−1 and P/4+1 both fall short of the displayed 28 and 30 by the same
δ = 29−P/4. After each accepted pair of lane words the checker charges
the actual crossing and reserves the positive cost of remaining cuts.

Whenever the sum of the two displayed remaining budgets is at most 21,
the opposite prefix must itself cost at most 21. The two cheap scans
certify its length is at most six, and the resulting port sizes are
covered by RankedAtlas. Moving the seam to the other wall does not
change these sizes. Try every feasible δ, subtract it from BOTH
accounts, exchange the two parities, and require a compatible shape
at their common layer. This compatibility test is only necessary: it
ignores all clock correlations across the meeting point. Failing every
such match excludes the branch. Both longer scans stop before cut 11.

## Replay

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0.
The path needs the previously published period-classified and
short-diagonal prerequisite modules (`RankedAtlas`, `RankedPartition`,
`RankedProject`, `RankedSevenTop` and `RankedSevenBottom`) and their
transitive dependencies. The wrapper additionally imports
`Period104Bridge`, `NinePeriod` and `AxialMinimum148`.

This packet builds its generalized Padded* modules in a separate
directory and leaves the older artifacts untouched. The original
H=104 export is also checked. The two most expensive files are
RankedBandDeepTop and RankedBandDeepBottom; use one job each and
allow roughly forty minutes in total for these two files.

The four generated files are partitions of Boolean conjunctions only.
12,415 matrix checks (981, 1131, 4475 and 5828) are partitioned using
the 8,212 visited prefix states in the untrusted traversal. All leaves
use `decide +kernel`; Python and the interpreter are not trusted for
soundness. From the project root after building RankedBand, run
`python3 regenerate_band.py` to compare all four files byte for byte,
or add `--output PATH` to generate a separate copy. No matrix dump or
candidate certificate is needed by the Lean proofs.

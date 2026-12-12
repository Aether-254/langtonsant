# The minimum positive translating period is 104

For any finite initial support, no positive translating period or
eventual read period is below 104. The standard blank-board trajectory
attains 104. The earlier period-classification packet proves
that every finite-support tail attaining it is standard, and
that its consistent read word is unique up to cyclic phase.

The proof combines four independent steps:

* The global fresh-axis clock and the exact axial short-period
  exclusion reduce a shorter candidate to a two-cell diagonal shift
  or a (3,1) shift at period 102, up to axis symmetries.
* The checked 38-clock eliminates the latter, since 38·3 > 102.
* The padded ranked-port certificate constrains every shorter
  consistent two-cell diagonal word to span at most thirteen.
* The certified span-thirteen closure forces a standard tail; its
  positive translating periods are divisible by 104.

No statement here forces a general finite-support trajectory to have
a translating tail at all. The universal highway conjecture remains open.

Run `bash check.sh <LEAN_PATH>` with all dependencies precompiled,
including PaddedSpan (short-diagonal), NinePeriod (axis-thirty-eight),
AxialAll and Period104Verified.

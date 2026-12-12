# A streaming sparse-cut detector

This is an executable version of the 18-column / seven-entry
capture criterion. For a chosen rotation, it simulates one trajectory,
storing a hash-set board and a count for each crossed column. At each
observation it inspects the cut 18 columns behind the head. It needs
no bound on the transverse range.

`counts_exact` relates the stored counters to the defined crossing
lists. `seek_exact` identifies the precise first accepting observation
within budget. `seek_sound` gives a standard tail in the indicated
direction. `seek_complete` finds some observation whenever **that
sparse-cut condition** occurs within budget: it suffices to look at
first arrivals exactly 18 columns beyond the cut since counts cannot
decrease. It does not claim all standard seeds meet this condition.

The executable regression uses seven black cells west of column zero.
It first accepts at time 809 through column zero. A timeout from the
sparse-cut detector leaves the orbit unclassified.

Run `bash check.sh <precompiled-LEAN_PATH>` with the published
`WindowHash` and `AxisCapture` modules and their dependencies built.

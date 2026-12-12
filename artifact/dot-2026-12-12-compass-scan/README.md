# Exact one-pass sparse-cut search over all four orientations

The ant's board is advanced once per step. Four separate cut ledgers
are updated from that one move. The streaming search returns the time
and the first matching orientation at that time (ties are ordered
north, east, south, west). No second simulation is needed to recover
the orientation.

`compassSeek_exact` proves the observation is the first in **any**
quarter-turn frame and `compassSeek_complete` finds a certificate if
one occurs in any frame within the supplied budget. At reach 27 and
nine entries, `compassNonet_sound` gives standard diagonal behavior
in the returned orientation.

In the executable one-black-cell example from nonet-online, the result
is time 1,775 in the unrotated frame. This smoke test is not a premise.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `NonetOnline` and `NonetWitness` and their dependencies.

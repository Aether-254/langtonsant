# Delayed sharpness of the L¹ discrepancy bound, on every trajectory

Import `HistorySharp` (namespace
`LangtonsAnt.FinitePassage.Span.History`). Replay with
`bash check.sh PATH` supplying **HistoryTransfer**, **PassageEnclosed**
and dependencies. No computation of any trajectory is required.

For every state s, supplied observation box z, delay R and integer
n ≥ 0, `sharp` proves the following on the **same unmodified trajectory**.

1. Use p = `fronts s z (R+1)` as a new initial box. This is the
   historical hull of z through the arrival at R+1; p need **not**
   equal z. Use q obtained by extending one side of p outwards by n.
   A side that works exists by escape from finite sets; it need not
   be a preselected side or the same for different parameters.
2. The raw threshold distance and the head-clamped initial front
   distance between p and q are both n. All departure observations
   at t ≤ R agree, including t=R.
3. There are exactly n disagreements over the entire subsequent
   trajectory. The witness gives a duplicate-free list of all their
   absolute departure times. The two running front tuples eventually
   coincide forever.

Indeed the trajectory eventually leaves even the rectangle obtained by
expanding all four sides of p by n. Expanding only the crossed side
preserves the full separation through R+1 and ensures later coalescence.
The exact discrepancy count then follows from the L¹ ledger.

`sharp` is purely about observations and requires neither finite ink nor
a legitimate z. `legitimate` adds that an ink-covering z gives two
ink-covering comparison boxes. `finite` supplies such boxes for each
finite-support initial state, `blank` for the fixed empty-board trajectory.
In particular `isolated` allows the sole mismatch of a unit padding to
fall arbitrarily late. There is no uniform elapsed-time cutoff based
just on the initial distance, even with the trajectory fixed.

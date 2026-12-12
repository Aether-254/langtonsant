# Two independent window tests for diagonal capture

For a finite-support orbit, `RecordBursts` is equivalent to eventual
translation of some positive period. It only asks that for some D > 0,
on arbitrarily long windows [T,T+n], a cardinal coordinate at the end
beats its previous record through T by more than n/D. Waiting before T
does not count. The direction may vary. In particular, if a translating
tail fails, every such record advance is o(n) **uniformly** in T.

The proof restarts the finite speed trigger on the board at T, beyond both
the initial support and the furthest coordinate seen through T. The initial
support contributes only a fixed additive offset. Conversely a translating
tail gives positive upper speed and already supplies bursts with T = 0.

`strip_iff_bursts_and_cancellation` shows that eventual confinement to a
bounded diagonal strip is exactly `RecordBursts ∧ TransverseCancellation`.
The second test asks that for every D and lower cutoff U there be a window
whose start and length n are each ≥ U, and for which D times the absolute
net change in x+y or x−y is ≤ n. These windows need not coincide with the
record windows. They do not have to stay inside any band. For nonzero
transverse drift with period P one necessarily has
`n ≤ P |Δ| + P² + P` on every tail window, so this second test eliminates
such drift once a periodic tail is known.

The universal window tests and classification of diagonal tails remain open.
No result here singles out the standard period. Run `bash check.sh` from
this directory in the release checkout (Lean 4.36.0, no Mathlib).


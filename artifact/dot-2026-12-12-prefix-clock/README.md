# Five-record prefix clock and minimum translating period 56

At a fresh eastward arrival, one of the next k=1..5 record advances
must take at least 22k steps. The k may vary with the observed board
and pose. By restarting at each certified delayed record, one obtains
the universal finite-support upper-speed bound
22 max(|x_n|,|y_n|) ≤ 22 R + n + 57 for a suitable R, and
P ≥ 22 max(|vx|,|vy|) for a translating period.

The strengthened two-column certificate and the earlier clock arithmetic
also give P ≥ 56 for every translating finite-support tail, and hence
every consistent read word. This does not show existence of a translating
tail or classify longer periods.

Verify using Lean 4.36.0:
`bash artifact/dot-2026-12-12-prefix-clock/check.sh`.
This regenerates the two larger certificate files, checks their exact
hashes, and then kernel-checks them. The full check can take tens of minutes.

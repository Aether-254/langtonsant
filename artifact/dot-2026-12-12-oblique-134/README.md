# Oblique drift (3, ±1): width and period

For every consistent word of period P ≤ 134 with drift (3,−σ),
σ = ±1, `LangtonsAnt.RankPorts.Delay.width_thirty_two` in
DelayWidth.lean puts all phase coordinates t = x + 3σy into an
integer interval of span at most 32. This statement is independent of
the eleven-launch proof. With ElevenCertified, Delay134.lean exports
`no_three_one` and `three_one_min`: this oblique drift requires
period at least 138, since P ≡ 2 mod 4.

## Geometry

There is one translation class per t, with representative (t,0).
A phase i has normalized clock i + σPy − 4t. Rank order is increasing
clock order, successive visits are at least four ticks apart, and the
incoming and outgoing bits alternate between agreeing and disagreeing.
At a wall the first visit cannot point outward; both walls have the
same parity and the width W is even. This fixes the initial turn rule
from either end. The gauge −4t keeps all edge lags within ±128.

Horizontal edges change t by one, vertical edges by three. A scanner
therefore keeps a horizontal port list and three delayed vertical port
lists. The two lists not touching the active layer are passed through
the matrix as passive entries; no spurious ordering between those
entries is imposed. Directed-edge matching of the incident lists uses
the arbitrary-drift rank lemma in DelayRank. BulkCorrect supplies the
packed exact difference-bound closure on the rows.

## Budget

Let z_d count vertical edges spanning depths d through d+3 from the
chosen wall. At each visit there is exactly one vertical incidence.
Thus a prefix of d layers contains z_0 + … + z_{d−1} new vertical
edges. Two such prefixes, one from each end, are disjoint when the
sum of their depths plus two is at most W, and their combined charge
is then at most P/2. If W > 32 it is at least 34. Taking sixteen
layers at both ends, either the top costs at most 36 or the bottom
costs at most 30: otherwise the combined cost is at least 68.

If the vertical queue at a cut has lengths (a,b,c), the horizontal
list has length a+c−b by conservation. The next layer has a+z visits
and the outgoing horizontal list has length b+z−c. Any internal cut
is crossed, so a+c > 0. This gives a floor on the cost of blocks of
four consecutive vertical edges. The checker also looks ahead three
steps using these counts and the alternating turn constraints before
computing a full clock closure.

## Uniform horizon

The same search covers all P ≤ 134 by padding the time at a phase on
the opposite wall, not by assuming shorter words have larger periods.
For the clock C of layer t and seam phase j, use

    C' = C + (134−P) * floor((C + 4t − j)/P).

This map preserves the gap on each layer. Every scanned edge is more
than a vertical step from the seam. Its signed clock offset becomes
the corresponding offset with P replaced by 134.

## Replay

Build DelayWidth for the independent transverse bound, or Delay134
for the period exclusion, and run AuditDelay.lean to list the public
axioms. The script `bash check.sh /path/to/repo` replays the additive
sources against the release dependency modules. To regenerate the four
mechanical partitions run `python3 regenerate_delay.py` after building
DelayScan; `--output PATH` emits separate copies. The traversal only
chooses partitions. Its 7,602 prefixes and 7,772 matrix checks are covered
by proofs with kernel reduction at the leaves, not by trusting the
interpreter or a generated lookup answer.

## Physical consequences

`Oblique134Verified` rotates a finite-support physical orbit into one
of the two checked (3,±1) cases. Thus every signed or exchanged drift
of component magnitudes 3 and 1 requires period at least 138. More
generally, below 138 the exact necessary physical roster is:

- standard period 104;
- signed diagonal (2,2) at 128, 132, or 136;
- signed diagonal (3,3) at 126, 130, or 134.

Only the first is asserted to exist. None of the additional diagonal
candidates is ruled out by these oblique certificates. The included
`NextBand` is a checked bridge for future diagonal span certificates.

Use the local `check.sh <precompiled-LEAN_PATH>` with compiled
`BulkCorrect`, `RankedProject`, `RankedPeek`, `ElevenCertified`,
`MidPeriodCases` and `Period126Verified` and their dependencies.

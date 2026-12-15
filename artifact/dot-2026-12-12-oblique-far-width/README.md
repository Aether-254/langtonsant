# Oblique drift (3,±1): 35 consecutive levels for P ≤ 146

`LangtonsAnt.RankPorts.Far.width_thirty_four` in `FarWidth.lean`
proves that any consistent cyclic word of period at most 146 with
drift (3,−1) or (3,1) has span at most 34 in x+3y or x−3y respectively.
The horizontal parity identity forces P ≡ 2 (mod 4).

No launch certificate is used here. This is a necessary geometric
condition, not a proof that such short words exist or are impossible.

This packet is additive. It leaves the older period-134 theorem and
its replay files unchanged and reuses the exact same checker `Delay.Query`.
The four numerical facts are:

| Drift | Wall | Depth | Ruled-out cost | Proof |
|---|---|---:|---:|---|
| (3,−1) | top | 16 | ≤40 | southTop_checked |
| (3,−1) | bottom | 18 | ≤32 | southBottom_checked |
| (3, 1) | top | 16 | ≤36 | Delay.delayNorthTop |
| (3, 1) | bottom | 18 | ≤36 | northBottom_checked |

A hypothetical larger span would be at least 36 by the wall parity
lemma. Then the two scans charge disjoint families of vertical edges:
16+18+2 ≤ 36, allowing for their three-layer separation. Their combined
cost would be at least 74 in either orientation, whereas P/2 ≤ 73.

## Why a shorter scanner works

Choose a cut j on the opposite wall and write a phase i in coordinates

    r = i−j mod P,    l = ±y + floor((i−j)/P),    t = x±3y.

The normalized physical clock is j−4t + P·l + r. Replace P by 134
in this last expression only. This can be a **contraction**, so global
monotonicity of the clock substitution would be false. However, at all
depths d < 18 inspected by these queries the transverse distance to j
is at least 19. Alternating horizontal (1) and vertical (3) steps
give a rate of at most two units per tick with a one-unit endpoint
correction. Each arc between j and the observed phase therefore has at
least nine ticks. In particular 9 ≤ r ≤ P−9. In one lift the retimed
clock gaps stay unchanged; distinct ordered lifts remain separated
by at least 134 + 18 − P ≥ 6 ticks. This is more than the four ticks
required by the matrix model. Each active edge stays away from the
seam, so replacing the period in the edge lag is sound as well.
The full argument is in `FarPadding` and `FarView`.

## Replay

Run `bash check.sh /path/to/repo` against a release containing the
dependencies listed in that script. Alternatively, after building
these dependencies, set LEAN_PATH and run `bash check.sh --direct`.
The three new searches use 107 resumable
kernel modules, in `order_far.txt`. Each module is a theorem proved by
`decide +kernel` leaves and structural partition lemmas from `FarWork`.
The interpreter generates split points only; no generated result,
cached arithmetic, or external solver is trusted.

After building DelayScan, run `python3 -B regenerate_far.py --direct` with
those dependencies on LEAN_PATH to compare
the generated sources. The traversal covers 13,070 prefixes and 13,645
matrix checks. The optional `--output DIR` writes a separate copy.

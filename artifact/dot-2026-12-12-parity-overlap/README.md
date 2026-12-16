# A parity-sensitive identification threshold

Import `PulseOverlap`, namespace `LangtonsAnt.Oblique.Clock.Pulse`.
Suppose two initial states each admit a translation from T, with
a positive period no larger than K. The read bits at times [0,n)
determine the **entire read word** among such states once

    n ≥ needed T K = T + max(W−1, 2W−5),    W = 2⌊K/2⌋.

For K=0,1 the class is empty and the threshold is defined to be
0. No support restriction, fixed starting pose, or common drift
is assumed. Agreement of reads alone does not assert equality of
physical drifts. This is an identification result among positives,
not a test that an unknown board exhibits translation.

## Proof

Returning headings force each period P to be even, and the
number of black reads in one period to have parity P/2. For equal
periods, this determines the final missing bit of one block. For
distinct periods P and Q, `overlap` needs T+P+Q−3 observations.
To see why, take P=2p the larger and Q=2q. Slide a Q-bit window
along the first word, starting at each of the P offsets.

* The p even and p odd starts each have total weight q times
  the first word's P-block weight (`weave`).
* All but the last start of each parity have the second word's
  Q-block weight by observation. The two remaining weights are
  equal, and their deviation from that weight is even.
* A one-step slide changes the weight by at most one, so there
  is no deviation. All Q-bit windows have equal weight, giving
  Q-periodicity and then equality of both full tails.

No coprimality of p and q is used, and the periods need not be
least. The cap formula follows since distinct positive even
periods no larger than W sum to at most 2W−2.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.

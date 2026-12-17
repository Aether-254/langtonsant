# Exact pointwise discovery optimizers

Import `SnowQuay`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay`.
All parameters are natural. B is the exact number of distinct
initial marks. We count distinct queried sites at times [0,N),
excluding the terminal head at N.

* `maxVolume B N` is the greatest attainable volume at horizon N.
  `forward` gives attainment and global optimality; the witnessing
  finite seed is `result B N N`.
* `maxTime B R` is the longest prefix with at most R repeat queries.
  `inverse` gives attainment and global optimality; the seed
  `result B R (Beacon.upper B R)` uses exactly R repeats and
  its next query is a repeat. There is no R ≤ 2B restriction here.
* `equivalent`: N ≤ maxTime B R iff N ≤ maxVolume B N + R.
  In particular, `all_fresh` characterizes volume N by R=0.

## Why one search suffices

`top B R N` explores the binary read tree to depth N. Each step
tests the alternating color rule on successive queries of a site,
the active-ink cap B and the repeat cap R. The predicate is exact
(`legal_iff`) and inherited by prefixes (`Legal.initial`).
The canonical north-facing seed realizes all active marks. If
fewer than B are needed, `paint` adds the difference strictly east
of the queried box. `same`, `pose`, and `unused_extra` ensure
the reads and poses through the experiment are unchanged and no
extra mark is queried. There is no claim of agreement afterward.

For an arbitrary cutoff N, let H be the inverse optimum and
L=min(N,H). Every retained prefix has length ≤ L and volume at
most the unrestricted optimum at L. Some seed reaches L under
the repeat cap. A volume-maximizing seed at L therefore meets
that cap too. Hence maximizing **length plus volume** attains
both coordinate bounds at once (`joint`). At R=N this returns
the forward optimum, while the inverse search stops by

    Beacon.upper B R = floor((11R + 10B + 23)/4).

## Arbitrary colors outside the experiment

On arbitrary boards, including infinite support, now let B be a
cap on distinct **initially black sites queried in [0,n)**, not
the total support. The same forward and inverse extrema apply
(`active_volume`, `active_time`). `replay_active` normalizes any
such tape to an exact-B finite seed at the origin facing north,
preserving the reads and volume without claiming unchanged
absolute positions. `monotone` shows both output coordinates
are nondecreasing when any or all of B, R, N increase.

The proof is symbolic. These are terminating algorithms, not
large numerical runs or claims of efficient asymptotic cost.
Different inputs may use different seeds. Run `bash check.sh`
for a strict replay and axiom audit.

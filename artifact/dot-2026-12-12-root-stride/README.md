# Every fourth query: exact one-color thresholds and exterior bounds

Entry point: `import Stride`, namespace `LangtonsAnt.RangePower.Root.Stride`.
Use Lean 4.36.0, Python 3, and a compiled `Duo` with its dependencies
on an absolute colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

## Exact thresholds

A window of n queries counts positions at times T,…,T+n−1. The
terminal position at T+n is not charged. For a fixed starting point,
take the samples T,T+4,T+8,…,T+4(k−1). They are covered by a fixed
list of at most m sites for at most the following number of samples:

| m | maximum k | last ambient length for one color |
| ---: | ---: | ---: |
| 1 | 4 | 19 |
| 2 | 9 | 39 |
| 3 | 14 | 59 |

See `limit checked`, `exact_stride`, `color_window` and `exact_color`.
Here a color means the ordered pair of coordinate parities. It is
not the board bit and not merely checkerboard parity. Every four
consecutive queries hit all four colors, always in the same order
modulo four on any given orbit. For the ambient column, fix *any*
one color and constrain only that color's queries to m sites. The
first such query may be offset by three from the window start.

Upper bounds allow arbitrary boards, headings, windows, and a list
chosen after observing the window. It may repeat entries but must
not change during that window. Lower examples already use finite
boards. For the sampled column they start north at the origin with
sites (0,0), (0,2), (0,4) truncated to length m. For the ambient
column the same paths are preceded by three queries and translated
to realize each color. The 60-query result forces four sites in
*each* of the four classes, hence at least sixteen in total. The
total is a lower bound, not a claim of sharpness.

## Exterior queries

For a monochromatic list of at most m sites (1≤m≤3), `missing` shows
that V hits out of F observed same-color queries obey

    V + floor(F/(5m)) ≤ F.

For a list of length r of arbitrary colors, let E be the number
of the n queries outside the list. Then `escape` and `exterior` yield

    (16−r) floor(n/60) ≤ E,
    (44−3r) max(n−59,0) ≤ 120 E.

Use truncated subtraction. For 8≤r≤12, `mixed` also gives

    (12−r) P(n) + (r−8) floor(n/60) ≤ E,
    P(n) = floor(max(4 floor(n/4) − 22, 0)/24).

For r=11 and n=120 this gives ten exterior queries. No optimal
exterior density is asserted.

## Verification

The untrusted `stride.py` partitions the 47,904-node adaptive
scan into 27 reductions and 38 joins. Lean checks each reduction,
each budget test and all child choices. The supporting proof charges
the distinct sampled tape keys to the proposed list. It retires a
branch after the fourth key and checks earlier sample counts along
the way. The finite lower witnesses are replayed directly, separately
from that upper bound. The generated source digest and all printed
axiom reports are checked by the replay script.

# One-active-site labels on arbitrary finite intervals

Work in `LangtonsAnt.Bilateral.Active.Labels`. For any T satisfying
the two obligations of `Cadence.Test T`, any source (including an
infinite board), and any duplicate-free sample of z times in [b,b+n)
with at most one active black site, `bound` proves

    z ≤ (T+1) + (floor((n−1)/(T+1)) + 1),
    (T+1) z ≤ n + (T+1)² + T.

The first inequality uses natural subtraction. The second includes
n=0. The constants are independent of the orbit and starting time;
no prior translational, standardness or nontranslation assumption
appears. This strengthens a per-source additive bound.

## Why the correction is finite

At a sampled time count a current black site if it is queried at
any nonnegative lag. Turn the heading north and center the head.
Erasing all other ink preserves the entire infinite future tape.
The empty case gives the blank label. Otherwise the sole active
mark lies at the first blank contact coordinate for a unique t.
The exceptional roster lists the blank label followed by the
singleton labels at blank indices 0 through T−1. Some coordinates
may be repeated. This deliberately includes a possible initial
black head at contact zero.

`roster` uses a short label **only before an immediate translating
suffix**. Once a translating suffix starts, the previous Cadence
screen forces a pending mark with contact time t≥T and a white
head. A repeated exceptional full future tape, even at unrelated
positions or headings, would force an immediate translation from
its earlier occurrence. Hence at most T+1 sampled labels need
be set aside over the whole orbit.

Every remaining sample has a physical countdown of length ≥T.
Two such samples at positive gap d≤T cannot be separated by the
first contact, and d=t would have a black head. If d<t, the same
physical site is still pending at the second sample. The two blank
comparisons would violate the marker. Spacing by T+1 gives the
quotient term. These thresholds are conditional on the screen;
neither constant is claimed optimal.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveCadence` and its dependencies. Both modules are rebuilt and
all 17 theorem axiom reports compared exactly.

# Exact obstruction to an aligned southwest continuation

Work in `LangtonsAnt.Bilateral.Active.Barrier`. Use the protected
entrance frame, x+y as weight, and x−y as transverse level. The old
side (strictly positive weight) is arbitrary. All clocks t in the
following statements are measured **after alignment**.

## A finite set, not just two extreme levels

Call a site clean if its x−y is outside both [−2,8] and [68,78].
The fixed set `spur` consists of the clean **black** sites of
`run trailStart trailDelay`, with trailDelay=52421. Such a site
was queried during that archival transient. The packing box gives

    −71 ≤ x ≤ 56,    −79 ≤ y ≤ 48,    −119 ≤ x−y ≤ 135.

At each clean point p with nonpositive weight the literal aligned
limit is white. The depth-b aligned sample (b≥26) there equals the
archival board at q=p+(2b,2b), hence differs from the limit iff
q is a spur site. Every spur site has weight <2: a higher one
would give a discrepancy in the guaranteed high-side agreement
region. These claims do not describe the sample inside either wake.

## Exact path transfer without a one-escape assumption

Suppose that the aligned limit has a standard tail at t with negative
weight drift. Write D=x−y at t and call the interval [D−2,D+8] the
new band. The result on disjoint wakes ensures all its sites are
clean. For every b satisfying

    b≥26,   4b≥t+8,   4b+(weight at t)≥11,

`transfer_iff` proves: the **entire** aligned pose paths agree
iff no spur site belongs to the new band. If there is a spur site q
in the band, the limit really queries q−(2b,2b) (`collision`), white
on the limit and black on this sample. A first disagreement occurs
strictly after t, at a translated spur site in the band; it is
a first visit on both paths with this white→black order (`contact`).
This is not an iff for eventual standardness after a disagreement.

## Why a standard limit under Falls must hit

Now also suppose `Descent.Falls`, which includes the selected,
protected one-extra-mark hypothesis. If the limit has a standard tail
at t, its drift is forced to (−2,−2), and `hits` supplies arbitrarily
late selected snapshots and arbitrarily large depths with an actual
first disagreement as above. Thus the new band contains at least one
black transient site. In particular `restriction` gives **even** D in

    [−126,−12]  ∪  [12,58]  ∪  [82,136].

These intervals are necessary, not a realizability classification.
Neither existence of a standard limit nor existence of the relevant
nontranslating source is asserted.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveWakes`, `ActiveDescent` and their dependencies. Both modules
are rebuilt and all 22 theorem axiom reports compared exactly.

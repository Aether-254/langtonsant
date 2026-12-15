# The exact last local query needed to settle a positive tape

Import `LastPortal`, namespace `LangtonsAnt.Oblique.Clock`.
Call an initial coloring R-local when all its black points are in the
closed radius-R square centered at its initial head. An observation of
length n contains the reads at times 0, …, n−1. The comparison states
may start with a different origin or incoming heading.

## Exact information, with no periodicity assumption

For **any** R-local state s, `certain_iff` proves that these are equivalent:

1. Every R-local state that agrees with the first n reads of s agrees
   with the whole infinite read word.
2. Every point of the initial R-square that s will ever visit has
   already been visited strictly before n.

For sufficiency, match the two starting frames by translation and a
quarter rotation. Equal initial colors on the queried footprint are
equivalent to equal readings. Outside the R-square both boards were
initially white. For necessity, toggle just one still-unseen future
local query: the prefix survives but some future reading differs.

## Executable answer for a translating source

Now assume a genuine `HighwayFrom s T P v` with P > 0. From only
R, T, P and the first T+P readings xs, `lateDeadline R T P xs`
reconstructs the trace in a canonical frame and returns the least n
satisfying condition 2. The finite scan is justified by the new
`near_late` bound, which applies even without a support restriction.

If the source is also R-local then, for this same deadline D:

* `late_positive`: for n ≥ T+P, every compatible R-local completion
  has a period-P translation from T **iff** n ≥ D.
* `family_positive`: for P ≤ K and n ≥ T+P+K, every compatible R-local
  completion has **some** positive period ≤ K from T **iff** n ≥ D.
  Two such periodic tails agreeing through both block lengths have
  identical infinite read words, even with different proposed periods.

Here the source is assumed positive, not inferred from a finite
repetition. The independent finite-only implication is `Echo.force`
in the generic-read-horizon packet. No claim is made that failure to
translate from T prevents a later highway.

## Scale

At T=0, use `deadline R P xs`. Writing S = max(|vx|,|vy|),
`radius_sandwich` gives

    P floor(max(R−floor(P/2),0)/S) < D ≤ P (1 + floor((R+floor(P/4))/S)).

The lower bound uses a phase maximizing a coordinate that increases
strictly under translation. Its m-th copy has not appeared in any
earlier block. This gives the exact leading coefficient P/S, not a
claim that the displayed upper bound itself is attained.

`runtime.txt` samples one fixed phase of the canonical 104-bit word.
It is not the worst case over all phases. Run `bash check.sh` for the
Lean 4.36.0 build, manifest and audit. No inference depends on the
sample output.

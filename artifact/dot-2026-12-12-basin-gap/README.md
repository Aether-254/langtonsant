# The first discovery gap is two, and is sharp

Import `BasinGapReport`, namespace `LangtonsAnt.Basin.Gap`.
A positive translating period P with displacement v is given from
time T. Put M=‖v‖∞ and let K be the steady P-step increase in
distinct queried sites. No assumption on the support is made.

## Statement

* `gap`: either **K=P=2M** or **K≥2M+2**. In particular K=2M+1
  is impossible. `forced` gives the signed two-step stride if the
  discovery budget is at most 2M+1.
* `both_halves`: when P≠2M, the two time parities of the rank-zero
  phases separately contribute at least M+1. Parity in `half` is
  measured from the given onset T. Their sum is K (`sum`), so at
  K=2M+2 both bounds are attained (`saturated`).

## Why one thin entrance parity is enough

Rotate a dominant signed axis east. Conservation of axis parity
fixes the entrance axis at each physical site. The full displacement
labels therefore split into horizontal and vertical arrivals. Each
of the M column residues needs at least one of each. At budget M
for either kind there is just one height of that kind at each
sufficiently far column. This property is called thinness.

If the opposite kind of site repeats, the column must actually be
sparse, with at most two queried heights. Indeed, suppose there is
another site of the opposite kind. Its horizontal neighbor occupies
one side. Every visit to the repeated site then uses the other side
by thinness in the two neighboring columns. The vertical neighbor
is fixed by thinness in this column. Both entrance and exit would
be fixed throughout all visits, forcing the same read each time,
contrary to toggling.

With thin vertical arrivals, an east-to-west reversal requires a
later east entry over the same predecessor. With thin horizontal
arrivals, a west-to-east reversal requires a previous east departure
to the same destination. Either would force a sparse column and
is excluded by the two-site crossing theorem. In the second case
a westbound launch P sites inside the ray could never turn back
within 2P steps, contradicting the positive translation. Thus either
kind of thinness forces the ballistic period 2M.

## An infinite-board witness

`Punch.seed` faces east at the origin, with a black site at each
positive odd x on y=0 and no other black sites. The eight-step
physical cycle is checked symbolically by an induction at the
advancing frontier, not merely by matching a finite prefix.
Two already-read relative sites in the preceding column are included
in the starting invariant. The exact rank-zero phases
[0,1,2,5,6,7] are checked by ordinary kernel reduction.

`Punch.sharp` has (P,v)=(8,(2,0)), K=6, three rank-zero phases of
each parity, and one initially black discovery per late period.
That last gain forces **every** translating period, even at a later
onset, to be divisible by eight (`Punch.divides`). The board has
infinite support; there is no finite-board attainment claim.

Use `bash check.sh --direct` with Ford, Tier and prior prerequisites
prebuilt, or `bash check.sh` if their modules are exposed to Lake.

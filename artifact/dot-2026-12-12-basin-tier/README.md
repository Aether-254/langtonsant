# Shorter clean slabs and a 16-for-one correction

Import `BasinTierWindows`, namespace `LangtonsAnt.Basin.Tier`. This
uses the six-height theorem and the Spray first-discovery definitions,
not any seventh-rate table. There are no support restrictions.

## Any window

Let D be the maximum absolute change of either coordinate from i
to i+n, V the number of different sites queried at times i through
i+n−1, and C the number of those sites black at the **start** of the
window. Each site contributes at most once to each count. The piecewise
bound `exact_cost`, applied to the state at i, is

    min(1,D) + 3·max(0,D−1) + 2·max(0,D−3) + max(0,D−9) ≤ V + 16 C.

Thus `window` proves **6D ≤ V + 16 C + 17** for all windows.
When D≥9 the left-hand expression above is exactly 6D−17.
`budget` also allows any covering list for the black sites at the
start. The right endpoint is not charged as a query.

### Proof and local tests

Rotate a component of greatest advance to point east. Every cut X
strictly between the two endpoint x-coordinates gets at least two
distinct heights by axis alternation. For w=1,3,9 consider the first
arrival at X+w when that column is reached. A width-w test is clean
if no site queried strictly before this arrival in X through X+w−1
was initially black. `Pass.nested` proves the downward implication for
smaller widths, using their own earlier first arrivals. Erasing the
eastern half-plane leaves this prefix unchanged (`local_replay`).

* At width 1, adjacent pairs would remain monochromatic and return
  immediately in the absence of three consecutive heights. This
  forces three, with no constraint on any later column.
* At width 3, four consecutive allowed heights cannot suffice. Two
  small tables with 3 and 8 proposed masks check all return transitions
  for the two possible launch parities (`low_valid`, `high_valid`,
  ordinary kernel reduction). No simulated interior read is allowed
  beyond the first three columns. Together with the three-height block
  and adjacent partners this forces at least five heights.
* At width 9 use the previous six-height theorem.

If a test cannot be used, a queried site whose initial color was black
accounts for the shortfall: one unit at width 1, two at width 3, one
at width 9. Each such site can affect at most w starts of width w;
the three ledgers cost at most 1+2·3+9=16. Count the starting column
once when D>0. The D−1 interior columns each pay three, those at
least three steps before the endpoint pay two more, and those at
least nine steps before it pay one more. `plan_add` and `tally` prove
the partial sum without double-counting.

## Translating backgrounds

For a positive physical translation period P, put M=‖v‖∞. Let K
and C now denote the exact steady P-step gains of V and of the
initially black site count from the original start. The relation
`limit` is

    6 M ≤ K + [min(1,M) + 2·min(3,M) + min(9,M)] C.

The rank-zero interpretation of C is unchanged. Each affected
class issues tickets to at most min(w,M) distinct column residues
at that width. These statements do not claim optimal constants.

Run `bash check.sh --direct` with prebuilt dependencies on LEAN_PATH,
or `bash check.sh` in a checkout exposing them to Lake.

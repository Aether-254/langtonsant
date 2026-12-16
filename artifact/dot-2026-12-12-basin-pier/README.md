# Pier: the exact interior film over exposed diagonal contacts

Entry `import BasinPierReport`, namespace `LangtonsAnt.Basin.Pier`.
The only direct prerequisite is `BasinInletReport`. No tables.
Run `bash check.sh` from the artifact in a Lake tree, or set
`LEAN_PATH` to the already checked prerequisites and run
`bash check.sh --direct` with Lean 4.36.0.

Coordinates below are signed: `(x,y)` means physical
`(x,Grid.sign q y)`. A touch is a query at an actual natural time
on the whole trace. The two polarities have opposite time order
for the incident legs. No reflection of the ant rule is assumed.

* The junction is `(x,y+1)`, the two low sites are `(x,y)` and
  `(x-1,y+1)`. `Exposed` requires the start west of x−1, an
  initially white half-plane beginning there, and no visit to
  `(x,y-1),(x-1,y),(x-2,y+1)`. When either low site occurs, the
  entrance-axis phase `Cone.Mark` follows. In the zero-contact
  branch `Exposed.interior` requires that phase explicitly.
* `Exposed.low_iff` matches the two low contacts to distinct
  white junction routes. `only_south` and `only_west` give a first
  white and at most one trailing black when exactly one occurs.
  `Exposed.paired` characterizes the two-contact case by a
  `Film`: white, black, white, with at most one trailing black.
  The black route joins the two high neighbors. Neither an
  optional final read nor either possible ordering is claimed
  to be independently realizable.
* `Exposed.two` forces at least three distinct times at the
  junction and at least two at each high neighbor; `Film.trailing`
  raises both latter counts to three if a trailing black occurs.
  With three consecutive low contacts `(x,y),(x-1,y+1),(x-2,y+2)`
  and exposure at both junctions, `triple` forces at least three
  visits to their shared high site `(x,y+2)`. Indeed, if two
  visits sufficed then both low edges would be fixed at every
  visit there, contradicting toggling.
* `wall_three` specializes this to an Inlet western wall at rank
  X+y+2 with start and white margin explicit. `breach_two` and
  `breach_three` need only the finite thirteen-slack Reed breach
  and a global vertical cap of eleven (`Cone.Thin`); the leftmost
  assumed low site lies in the fresh interval, hence strictly
  beyond its anchor column. These are conditional local query
  bounds, not width exclusions or a global classification.

# Geometry and spacing of fresh white triples

Import `SnowGust`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake.Gust`.

A triple at T means **three first-ever visits**, all reading
white, starting at T. The geometry below assumes T ≥ 2,
but does not require finite support or eventual translation.

* `predecessor`: the read at T−1 is black. Otherwise three
  white turns from T−1 would bring the third discovery back
  to T−2.
* `returns`: T+3 and T+4 revisit T−1 and T respectively,
  reading white and black. The pose at T+5 is what one left
  turn and step from the original T pose would give.
* `prior_pair`: if the black read at T−1 has a positive-time
  predecessor at its site, both T−2 and T−1 are old queries.
  This condition is needed only on this side.
* `pair`: if another triple starts at T+5, the position at
  T+10 is **exactly** the earlier position at T−2.
* `spacing`, `density`: the gap between two distinct starts
  is five or at least seven, and three ordered starts span
  at least twelve time steps.

Run `bash check.sh` for strict replay and axiom audit.

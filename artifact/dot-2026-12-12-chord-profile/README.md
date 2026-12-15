# Exact suffix geometry after one verified translating block

`import ChordOptimal`; namespace `LangtonsAnt.Oblique.Chord`.

This extends the fixed-start decision procedure in
`dot-2026-12-12-chord-decision`. In that notation, `Strip s T α β`
means that *every* position at or after T belongs to some signed
nonaxial strip of normalized width at most α/β (β positive).
The normal, its sign and the intercept are not part of the input.

## An entire width profile from a single return

For a finite state f, a time t and a positive period P, certify a
physical shift v by `Footprint.check f t P v = true`, or supply the
equivalent proof of `HighwayFrom f.toState t P v`. Now form

    let c := profile f t P v

The computation records the preperiod once, keeps the two extremes
over one translating block, and inserts earlier projections in reverse
order. There is no rerun per suffix or threshold. It uses t+P sampled
positions. This counts ant updates, not machine instructions: the
finite-state representation uses a list of black cells.

* `profile_checked` and `profile_iff` give, for **all** T and prices,

      Strip f.toState T α β ↔ 0 < c.scale ∧ β * c.cost T ≤ α * c.scale.

  The scale is the smaller absolute component of v. An axial shift
  gives scale zero and therefore no bounded nonaxial strip on any
  suffix. A zero shift is impossible for a positive physical period.
  Both signs are supported without needing the heading as an input.
* If the scale is positive, `minimum` proves that `c.cost T / c.scale`
  is attained and optimal even among different normal directions.
  The fraction need not be in lowest terms. `trace_iff` exposes the
  full interval check at a given intercept; the lower endpoint of
  the returned band works at minimum width.
* `c.first α β` is the very first eligible T, or none if there is
  no such suffix, by `first_some` and `first_none`. A finite first
  answer never exceeds t. `eventual_iff` needs only the price at t.
  `minimum_tail` identifies the earliest point at which the optimum
  for the infinite tail is already attained.
* The last two examples evaluate the profile on the standard seed
  and its quarter-turn. Both give cost 20 and scale 2; the width-10
  threshold holds from zero, and the smaller tested threshold never
  holds. The second example deliberately supplies a late witness
  (t = 7) and reads at a later phase (T = 333).

## Without a previously known return

`optimize f T α β hβ` first uses the total fixed-start solver. If
no strip meets the supplied limit at this T, it returns none.
Otherwise it returns the exact minimum over *all* nonaxial strips
containing that entire suffix. See `optimize_none` and
`optimize_some`. Use `verified_return` to extract a physical witness
from a positive decision. A negative result at one time or price
does **not** reject wider or later strips.

This is not an unconditional decision of eventual translation for
arbitrary initial boards. The simultaneous answers for every start
time require a verified positive-period return.

## Reproduction

Run `bash check.sh` on Lean 4.36.0. `axioms.txt` records the audits,
and `runtime.txt` records interpreter smoke tests, not proof premises.
The only additional core module here is `BoundedMemory`, used for
the nonzero-drift theorem. No Mathlib dependency.

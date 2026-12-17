# One local contact on a periodic orbit

Import `OrbitClass`. Namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit`.
Replay with `bash check.sh PATH`, supplying **GateWindow** and
**RibbonRawBare** and dependencies. This is the **parametric** packet.
The contact implications take `Span.Ribbon.Plans` explicitly. They can
be instantiated with `Span.Ribbon.Paint.Plates.plans` from RibbonPlans.
No plate, graph or period instance is evaluated here.

## From 96 signed probes to a complete literal cycle

`hit l r` is the existing 96-probe compact test applied to the cyclic
repetition of a list l starting at offset r. Its 17 positive and 79
negative queries refer to **departure** offsets below 452. Indices may
wrap and even coincide modulo the mask length. The test is not a
standalone proof that an arbitrary finite list is physically possible.

With Plans, if `hit l r=true` then:

* `occurrence`: l occurs on a legitimate orbit iff the complete scan
  gives precisely phase `phase r = (104−((r+426) mod 104)) mod 104`.
  This is the phase 94−r modulo 104.
* `joint`: an ordered primitive read name w realizes l iff that scan
  condition holds **and** w is the standard read word at the same phase.
* `residue` and `avoidance`: on a possible cycle, either this hit occurs
  in exactly one residue class modulo 104, or there are no hits. Every
  possible nonstandard mask avoids the signed contact at every shift.
* `word`: if the hit is in the two-lap geometric projection of any turn
  list w, full consistency is equivalent to positive length divisible
  by 104 and exact equality to the standard turn spelling at that phase.
  Impossible input lists are covered; a local hit is not acceptance.

`possible_iff` and `test_eq` preserve the original occurrence and
consistency answers. They search the supplied cycle for one contact.
Where none is found, they retain the original fallback, not a verdict.

## Why the history guards are legitimate

The original compact theorem needs a legitimate initial box, time ≥4
and both historical spans ≥37 at the query origin. `reobserve` and
`repeated` justify all of them: enlarge the enclosure, then move by a
sufficiently large common multiple of the read and mask lengths.
The resulting observation again has both literal names at the same
phase, on the **same board**. This does not require both axes to drift
and does not identify early records on changed boxes. The padding
horizon depends on the trajectory and the boxes.

For an actual legitimate view with a nonempty, **infinite exact**
mask suffix from T, `applied` separately transfers the lock to that
original trajectory. It uses the unguarded panel at
t = T + ((196−j) mod 104), j = phase r. Translation is certified from
t+2291 and standard reads from t+2300. Thus `deadline` gives onset
U ≤ T+2394 and standard alignment at U+9 ≤ T+2403. No such claim is
made on a finite fragment without the original physical hypotheses.

## Unbounded target

`all_inputs` identifies, without Plans, two forms of unavoidability:
a hit on every possible mask, or a hit on the geometric projection of
every consistent turn spelling. `reduction` and `geometric` show with
Plans that these are equivalent to ConsistentWordsAreStandard. Neither
unavoidability nor eventual periodicity of all finite boards is proved.

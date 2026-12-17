# A direct two-lap gate for turn-word consistency

Import `GateChecked`. Namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate`.
Replay with `bash check.sh PATH`, supplying **RapidShift**, **AuditBlock**,
**ClassBridge** and dependencies. No word-instance search is run.

## Projection, without an ant board

`project w` processes the finite read list twice, from the origin facing
east with a one-point historical box. It uses two tail-recursive passes,
one per lap. It keeps the geometric pose and running extrema, discards
the historical tick list after every step, and returns the second lap's
**departure** marks in order. There are no indexed lookups of w or
membership searches of prior marks. `same_profile` proves literal equality
with `Gauge.profile w` on **all** lists, including empty and impossible
inputs. This refers to the computation, not to what any actual old
enclosure must show on its first two laps.

`observed` extends the exact simultaneous observation theorem to arbitrary
nonempty read spellings, not necessarily primitive. `pair` proves that
consistency is equivalent to a joint realization of this literal projected
mask with the ordered primitive root of w. Primitivity of the supplied
list is not assumed or tested by the gate.

## Verdict and exact phase

For a boolean word w of length P, a direct scan of `project w` may yield
a phase j of the reference record mask (4, 37, 47, 94 modulo 104).
`iff_spelling` gives the full equivalence:
```
(checkConsistentWord P (atBit w) = true ∧ scan (project w) = some j)
  ↔ (j < 104 ∧ 0 < P ∧ 104 ∣ P ∧ w = turns P j).
```
Here `turns P j` literally lists the P certified read colors from phase j,
without a choice of orientation, reflection or further cyclic shift.
Thus a positive projection alone is *not* a reason to accept: the whole
turn spelling must match too. The same comparison works for any
function f sampled at positions 0 through P−1 (`decides`).

`exact_check P f` is literal equality of `check P f` and the original
`checkConsistentWord P f` for all P and f. The gate compares turns if
the projection is standard; otherwise it performs the original
consistency test on the sampled spelling. No assumption is made on f
after its first P positions. This includes P=0.

`classification` reformulates ConsistentWordsAreStandard as: every
consistent spelling has a standard two-lap projection. The proof uses
the certified physical record converse. It does not show that this
unbounded condition holds, nor that all finite seeds translate.

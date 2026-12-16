# The one-escape branch must visit arbitrarily negative levels

Work in `LangtonsAnt.Bilateral.Active.Descent`. Assume the **actual**
source s has no positive-period, nonzero-displacement translating
suffix. Fix a patch c and the protected one-extra-mark hypothesis
`Exception.Ray c a d x` from ActiveException. The depth b of each
selected launch obeys b≥26. In the normalized snapshot frame the
same core enters the canonical seed frame at time a, origin x and
heading d. Use this second frame for all x+y levels.

## First discrepancy after alignment

Write u for this fixed normalized core entry. The aligned origin
on the **source's** absolute time axis is

    restart(n,a,b) = n + a + 104·(b+13)+49 + 52421 + 104·(b−2).

`Selected` records the launch, the protected entry and that the
reference did not query the old side before alignment.
`Selected.initial`, `placed` and `word` give the full pose and read
conversion, including both heading rotations. In the entrance frame
the aligned pose is always ((35,−41), south).

`forced` proves that at **all sufficiently late selected snapshots**
the aligned actual sample and `Align.limit u` must ultimately read
different bits. They agree on every read before a first discrepancy j
and every pose through j. The discrepancy is a first visit on both
paths, with opposite next headings. Crucially,

    x+y < 2 − 4b,       4b < j+8.

These are the common position and the time measured from the
alignment. The order of the unequal colors is not prescribed.
`observed` converts the first discrepancy back to the actual source.

If there were two complete agreements at **different** restart times,
the source would have equal whole read suffixes, hence a nonzero
translation. The proof does not assume monotonicity of the chosen
depths: after any complete agreement, wait until the next snapshot n
is itself beyond that absolute restart time. The two absolute times
then differ regardless of their depth corrections.

## Consequences

`Falls.below` says the limit goes below every fixed x+y level
arbitrarily late. In particular it is not bounded below. A physical
translation with any positive period, if present, has strictly
negative x+y drift (`Falls.negative`): a nonnegative drift bounds
the whole future below, including the finite initial segment.
No existence of a translating limit or a nontranslating source is
asserted.

`alternative` states the application under nontranslation, cofinally
many snapshots with ≤k active marks, and `Floor k` (every finite
nonstandard orbit needs at least k active marks). The smaller core
may still drop **at least two** marks; only the single-drop branch
carries this conclusion.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveSweep`, `ActiveAlign` and their dependencies. Both local
modules are rebuilt and all 16 theorem axiom reports compared exactly.

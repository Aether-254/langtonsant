# Exact prefix feasibility and tape recovery with both a radius and a count

Import `BucketPrefix`, namespace `LangtonsAnt.Oblique.Clock.Bucket`.
The supplied information is a radius R about the initial head
in the max norm, an **exact** number N of distinct black sites,
and a list xs of observed reads. The pose is not supplied. Let
A=(2R+1)² be the area of the initial square.

## Finite observations

`accepts R N xs` decides whether **any** such start realizes the
observations, including impossible observations and N>A. Test
ordinary R-feasibility first. Among first visits inside the square,
let b and w count black and white reads respectively, obtained as
`owed R xs true` and `owed R xs false`. Then the exact additional
condition is

    b ≤ N ≤ A − w.

The lower bound is mandatory ink, and the upper bound leaves
enough sites to place all unobserved marks. The construction
`furnish` fills arbitrary unused slots. Only the proof uses the
whole square; the decision procedure needs the observed trace
and integer arithmetic, not a search over boards.

## When is the entire future determined?

For any actual source satisfying these priors and producing xs,
`locked_prices` says that every other such start has the same
infinite read stream iff at least one of these conditions holds:

* every ever-queried site in the square has been seen;
* b=N, i.e. all initial black sites have been seen;
* N+w=A, i.e. all initially white sites in the square have been seen.

No eventual periodicity is assumed. The first condition refers
to the future and need not itself be decidable here. If none
holds, swapping one unseen queried site with an unseen local
site of the opposite color gives a counterexample of the same
count and pose. In the converse direction `align` handles
completions in unrelated coordinate frames.

Run `bash check.sh` to verify the manifest and replay Lean
4.36.0, including the axiom audit and small examples.

# Exact periodic growth of the last-observation deadline

Import `PortalGrowth`, namespace `LangtonsAnt.Oblique.Clock.Growth`.

Fix a genuine positive translation `HighwayFrom s T P v`; write
S=max(|vx|,|vy|)>0. Let D(R) be one plus the time of the **last
first visit** to a point of the initial R-square. A repeated visit
does not count. Equivalently D(R) is the minimum observation length
covering every point that will ever be queried in that square.

Then **D(R+S) = D(R) + P** for every R ≥ J, with an explicit cutoff:

* B bounds the distance from the initial point throughout the
  transient and the first block (times 0 through T+P−1).
* For each coordinate magnitude a use gap S−a if a<S, and S if
  a=S. Let m be the smaller gap. Thus m>0, even for axial and
  diagonal drifts.
* J = B + S (1 + floor(2B/m)).

`step_at` proves this law. `universal` uses B=floor((T+P)/2), which
works on every run by alternating horizontal and vertical moves.
`intervals` and `residues` turn the recurrence into an exact formula:
for R ≥ J, set r=(R−J) mod S. Then

    D(R) = D(J+r) + P floor((R−J)/S).

No assumption on the initial coloring is needed for this geometric
law beyond the translation itself. For R-local initial states it
gives the exact complete-word observation threshold via `certain_iff`
and, under their stated minimum prefix lengths, the positive
classification thresholds of `late_positive` and `family_positive`.
It does not give a worst-case optimum over all translating sources.

## Why the recurrence is exact

Once enough copies pass, translated points are outside the entire
transient and first block. Slower coordinates have fallen behind by
at least the diameter of the base box. Taking one further period
then increases the required square radius by exactly S. A repeated
visit has an earlier witness that can be shifted forward or backward
by one period: those early exceptional points are already excluded.
`covered_shift` transfers the coverage problem in both directions.
A coordinate-maximizing phase ensures the actual last first visit is
not earlier than this stable regime.

## Skipping large radii

`quick R T P xs` takes only the first T+P genuine reads xs and these
three numbers, not the board, pose or drift. It reconstructs the
observed B and a rotated copy of v, leaving S and m unchanged.
It computes D(R) with a scan radius below J+S regardless of how
large R is. `quick_eq` and `quick_iff` justify it; neither infers a
translation from the sample alone.

Run `bash check.sh` for the manifest, Lean 4.36.0 rebuild, audit
and sample evaluations. The evaluations are not used in proofs.

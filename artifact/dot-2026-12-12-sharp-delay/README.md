# Independent sharp speed bound via finite paired delays

The namespace is LangtonsAnt.WhiteBarrier.RecordDelay.Paired. This proof
does not import a checked width-ten roster or any roster hypothesis. Its
extra finite calculation extends the small WindowDelay frontiers through
13 completed excursions. The resulting no-seed fee grows **faster** than
the time spent per column by the standard highway.

## Results

Let X ≤ Y, D = Y−X and s.pos.1 < X. Suppose the ant has reached x ≥ Y by
the supplied endpoint N and the trajectory up to that endpoint stays in
B ≤ x+y ≤ B+11 whenever X−1 ≤ x ≤ Y. Motion west of X−1 is unrestricted.
No parity assumption is required.

* `box_pattern`: if the finite box X ≤ x < Y, B ≤ x+y ≤ B+11 is initially
  white and 54D > N+939, a complete six-column canonical pattern has been
  seen before N, starting at x ≥ X+11 and ending strictly before Y. Neither
  the right edge Y nor its exterior is assumed clear.
* `rectangle_seed`, `rectangle_standard`: with an initially white eastern
  band (all x ≥ X in the same height interval), the same test gives a
  verified AtSeed witness by N and a standard southeast highway. The
  sharper `rectangle_trigger` tests
  2(Y−s.pos.1) + 4 toll(D−11) > N+1.
* `speed_iff_standard`: for a finite-support orbit eventually in a strip
  B ≤ x+y ≤ B+11, the quantity 54 x_n − n is unbounded above iff the
  standard southeast highway is eventually followed. This test is not
  vacuous on standard tails: every 104 steps increase the lead by four.
* `periodic_gap`, `periodic_rate`: under the same finite-support and
  eventual strip assumptions any translating period P with displacement v
  has 52|v₁| = P or 54|v₁| ≤ P. In particular 52|v₁| ≤ P, sharp for the
  standard highway. The proof by itself does not assert capture.

The additional arrival thresholds are the following. If the endpoint
is at least d columns east of a tested cut inside the localized fresh
corridor and there was no seed on or east of that cut, at least a east
entries must have occurred at the cut:

    d    0  1  2  3  5  6  7  13  14  15
    a    1  2  3  4  5  7  9  12  13  14

The sum of a−1 over distances from zero to d is `toll d`. In particular
toll(d) ≥ 13d−92. Telescoping actual crossing counts and one horizontal
phase bit gives the full starting-position fee. The verifier does not
assume that nominal wall-legal entries are always attainable.

## Reproduction

Prepare the imports of `LocalPattern` (including that module) using
Lean 4.36.0. Put their absolute olean directories on LEAN_PATH. Then:

    bash check-layers.sh /absolute/path/to/fresh-workdir

The untrusted Python generator writes a shared data module, 44 small
proof shards and four assembly modules, not committed generated sources.
The script checks their byte hashes against Paired-SHA256SUMS and runs
Lean with one thread, comparing audited theorem dependencies. Generation
and proof checking use the same bit positions and crossing conventions as
WindowDelay. The paired Boolean replay is proved exactly equal to the
reference checker for every input. Reference time: about 2m41s for the
49 generated modules, plus about 8s for the three handwritten modules,
excluding prebuilt imports.

Complete dependency and certificate check with Lean 4.36.0:

    bash artifact/dot-2026-12-12-sharp-delay/check.sh

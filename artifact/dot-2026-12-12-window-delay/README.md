# Finite delays and a local speed trigger in a fresh strip

Use the notation of LangtonsAnt.WhiteBarrier.RecordDelay. Assume only:

* initial x < X−10, initially white cells at x ≥ X−10 within B ≤ x+y ≤ B+10,
* axis parity (B+1) mod 2, and
* confinement to that strip from time zero through time N.

There is no finite-support assumption, no future confinement assumption,
no assumed period, and **no roster closure premise**. Set D = x_N−X.

* nine_entries: if D ≥ 7, the ant has entered x ≥ X at least nine times.
* eleven_entries: if D ≥ 13 and the canonical seed has not been met through
  N, the ant has entered x ≥ X at least eleven times.
* finite_rate: 34D ≤ N+171.
* fast_seed and fast_standard: if 42D > N+267, a canonical seed has already
  occurred by N and the full future is eventually the ordinary standard
  highway with southeast drift (2,−2). These tests are necessary delays
  or sufficient triggers; no converse or attainability is asserted.
* periodic_rate: every translating period P of a finite-support orbit
  eventually confined to such a strip satisfies 42|v₁| ≤ P. For this last
  result no initial parity or white-band assumption is needed.

The exact charge for D ≥ 0 is
2(x_N−x₀) + 32 max(D−6,0) ≤ N+1, with an additional 8 max(D−12,0)
unless a seed has already occurred. Count actual east crossings of
disjoint cuts, then telescope the one-bit horizontal phase. No estimate
on time spent in west gaps is needed.

The checker uses finite frontiers of an unbounded half-strip bitmap and
a running record ceiling, packed into a Nat. A launch blocked by the
walls or by first_east_six can be ignored under the hypotheses. During
the first eight excursions even reaching X+7 is a check failure. For
the next two it is reaching X+13 without an actual seed. Timing out is
always a failure. The checker never trusts its generator, table order,
or estimated frontiers.

Build with Lean 4.36.0 after TightFreshFront and TenClassification (and
their existing import closures). The generated modules are separate to
bound kernel memory. Use the olean directory and dependencies on LEAN_PATH:

    for f in WindowDelay WindowDelay8 WindowDelay9 WindowDelay10 WindowSpeed; do
      lean -j1 -M1536 -DwarningAsError=true -o "$f.olean" "$f.lean"
    done

Reproduce the three numbered modules with python3 make_delay.py. The
numbered modules and final proof took about 90 seconds total on a single
Lean thread in the reference environment, excluding existing dependencies.


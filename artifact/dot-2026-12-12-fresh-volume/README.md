# Exact discovery rate on any translating trajectory

Import `FreshPrice`, namespace `LangtonsAnt.Oblique.Clock.Survey`.
There is no assumption on the support of the initial coloring.

Write q(i) for the queried point at time i. Assume a physical
translation by v every P>0 steps from T. Let B cover q(0) through
q(T+P−1) in a Chebyshev square about q(0), let S=‖v‖∞, and put

    m = min(g(|vₓ|),g(|vᵧ|)), where g(a)=S if a=S, S−a otherwise,
    K = 1 + floor(2B/m),   N = T+P·K,   J = B+K·S.

`Growth.gate` supplies the gate used in the theorems at this K.
The same statements allow any K proved to satisfy that gate.
A translation has v≠0, so m>0. The conclusions count **distinct**
queried points, not updates.

* `first_shift`: for every i≥N, q(i) is a first visit exactly when
  q(i+P) is. The ant need not reach any particular standard phase.
* `temporal` and `temporal_blocks`: let reach(n) count distinct
  points strictly before n. With δ=reach(N+P)−reach(N), every
  n≥N and k≥0 satisfy reach(n+kP)=reach(n)+kδ.
* `spatial`: tally(R,n) counts only the points in the radius-R
  square. For R≥J and n≥N it satisfies
  tally(R+S,n+P)=tally(R,n)+δ.
* `perimeter`, `positive` and `price`: ‖v‖₁ ≤ δ ≤ P, in particular
  δ>0. The lower bound projects the walk onto the signed Manhattan
  direction: to make k‖v‖₁ units of progress it must have visited
  at least that many different integer levels. Taking enough
  periods rules out any smaller steady increment.

`FreshVolume` proves the recurrence. `FreshPrice` proves the
projection bound. Run `bash check.sh` to verify the manifest,
replay the Lean 4.36.0 sources and compare the audits.

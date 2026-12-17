# Exact positive-rate certificates with no supplied numerator

In `LangtonsAnt.Bilateral.Active.Certificate`, a ticket contains
only a binary period word w, a two-block size B and a lookahead M.
Its score q is the computed number of phases at which at most k
currently black sites will ever be queried, counting the current
position. The denominator Q is the length of w.

`accept k a` combines LassoSeed, ActiveWitness and ActiveTrace.
It requires a valid immediate period, qualification at time zero,
a positive score, and the visible two-block upper test at q/Q.
Invalid tapes, Q=0, B=0 and q=0 cannot pass.

* `matching`: existence with specified q,Q is equivalent to q>0
  and `Optimum.Best k q Q`. Here the pair must be **attained** as
  stated; reducing or rescaling a fraction need not exhibit a
  translator at the changed period. An optimum witness sampled
  from one period already includes every qualifying lag.
* `finite`, `membership` and `criterion`: a finite immediate
  translator realizes the bound, every realization of the same
  tape has the same qualifying phases, and all uniform rates are
  determined by integer comparison with this score and period.
* `exists_iff`, `example_iff`, `threshold`, `above`: acceptance
  is possible exactly at positive optimum, equivalently when a
  finite normalized translator can start with at most k active
  marks. This includes every k≥11. No exact minimum is asserted.

This is verification of supplied data, not a negative test for
zero optimum. There was no numerical trial.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveWitness` and its dependencies. Both modules are rebuilt
and all 16 theorem axiom reports compared exactly.

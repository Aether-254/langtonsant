# Vanishing padding plus errors restores exact common observations

Import `RepriseWeight` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise`).
Replay with `bash check.sh PATH` supplying **RepriseAtlas** and its
dependencies. No simulation or instance search is needed.

Fix initial thresholds z. Vanish means that for every c,N some
n≥N admits a start t and observer p with

    c · (gap(p,z) + Hamming(w[0:n], observed[t:t+n])) < n.

The raw L1 gap concerns initial walls, not the historical fronts at t.
There is no containment hypothesis and no common sequence of starts
or boxes is assumed. Uniform means every target prefix occurs as a
complete factor inside every sufficiently long target interval.

* `transfer` charges the Hamming error at z by the displayed sum.
  `vanish_iff` and `Vanish.change` show equivalence to vanishing
  Hamming error with z fixed, independent of which fixed baseline is
  used. `harvest` is finite: if every L-window of w contains the
  first m symbols of w and the displayed unscaled sum is ≤e with
  L(e+1)≤n, then an exact m-symbol match at **z** starts and ends
  within the first L(e+1) comparisons.
* `fixed_iff`: for uniformly recurrent targets, Vanish is equivalent
  to exact prefix matches at z with arbitrarily late starts for every
  length. This part works for arbitrary boards. `cheap_iff` gives the
  same result with any two strictly positive integer weights.
* `marked_iff` and `common_iff`: on a finite-support trajectory
  and for a uniformly recurrent target containing a 1, Vanish is
  equivalent to an **entire infinite exact suffix**. It can be
  realized at arbitrarily late starts at every fixed observer
  (`Everywhere`). The nonzero premise is necessary in the
  characterization: the additional case in `vanishing_iff` is
  silence on a nontranslating orbit. No such orbit is asserted.
* `physical_iff` assumes a translating tail instead of finite support,
  and needs no nonzero hypothesis. On any standard highway,
  `standard_split` gives exactly the 313 atlas words when only
  mismatch is charged, but only the 104 full rotations when raw
  padding must vanish in proportion too. The comparison is among
  uniformly recurrent targets; no target period is prescribed.

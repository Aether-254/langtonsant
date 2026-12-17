# A silent benchmark and a fixed target detecting translation

Import `NoisySignal` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy`).
Replay with `bash check.sh PATH` supplying **NoisyOriginal**,
**CostQuiet** and dependencies. No numerical instance is evaluated.

For a finite-support trajectory with **no** translating tail:

* `all_sparse` and `all_contrast` give a single long-window cutoff
  for any prescribed reciprocal tolerance. Uniformly in the initial
  observer p, start t and even nonperiodic target w, the difference
  between the actual Hamming count and the target's mark count,
  multiplied by the tolerance denominator, is strictly less than n
  for every longer window of n departures. No containment is needed.
* For q>0 and a q-periodic target w, `silent_rate` makes Budget
  equivalent to a.err·marks(w,q) ≤ r. The baseline z itself realizes
  this price exactly for arbitrarily late quiet starts, **chosen
  separately for each tested length** (`quiet_price`). This is a
  sharp additive-constant rate, not an assertion of uniformly
  bounded discrepancy in the lower estimate.
* A strict increase in r above this threshold suffices even for
  Outer. At equality one cannot generally replace the varying starts
  in the proof by a common start: on every trajectory and q>0,
  `no_silent_outer` forbids Outer at rate zero against silence
  when both weights are positive. These are conditional statements;
  no nontranslating finite-support example is asserted.

For the constant **all-ones** target, a translating trajectory with
period P>0 and drift v has the exact Budget and Outer threshold

    q · a.err · (P − |v|₁) ≤ P · r

per q departures (`ones_unit`, q>0). In the physical unit P the
coefficient a.err·(P−|v|₁) is realized exactly on all kP prefixes
at one arbitrarily late common start and with p=z.

Finally, `ones_criterion` holds on every finite-support trajectory
for any fixed z, any padding weight, and **strictly positive**
mismatch weight. Translation is equivalent to strict improvement
for this one target: for some q>0 and integer r<a.err·q, Budget
holds. The same equivalence holds separately for Outer and for
ExactOnes (arbitrarily late common starts, p=z, equality at every k,
no additive slack). The quantifier over q is essential to the
normalization, not a prescribed physical period. This is a
characterization and not a finite negative decision procedure.

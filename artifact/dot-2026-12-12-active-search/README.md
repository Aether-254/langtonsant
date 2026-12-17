# A total exact-rate procedure on the positive domain

`LangtonsAnt.Bilateral.Active.Search.stage k n` is a finite test
for every k,n. It scans the tickets of ActiveCertificate whose
word length, two-block size and lookahead are each ≤n. A returned
ticket certifies the optimum exactly. All tickets returned by
different successful stages give the same rational price.

A stage eventually succeeds **iff the optimum is positive**.
Equivalently k is at least the minimum translating cap J. At
zero optimum every stage returns none; failing up to any one
chosen stage gives no general negative certificate.

* `seek k h n` starts at n and increases the stage until a ticket
  is found. The input h is a proof of positive optimum. The
  existential cutoff enters only the termination proof.
* `solve k h` starts at zero. Its returned index is the least
  possible maximum of the three ticket dimensions, not necessarily
  the least period or either least cutoff separately. `answer`
  certifies the returned data and exact attained numerator and
  denominator.
* For every k≥11, `eleven k hk` takes just k and the proof hk of
  that inequality. `price` characterizes every comparison with
  the optimum by integer cross multiplication.

This is a computability result, **not** an efficient algorithm.
The word lists and upper tests can be exponential, and no numerical
stage, search or example was executed. The exact J is not supplied.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveCertificate` and its dependencies. Both modules are rebuilt
and all 20 theorem axiom reports compared exactly.

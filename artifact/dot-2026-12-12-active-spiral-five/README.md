# Five eighths at the minimum translating cap

Let J be the **least** cap at which an immediate translator can
start. Low means at most J active marks, counting currently black
sites queried now or later. In
`LangtonsAnt.Bilateral.Active.SpiralFive`:

* `suffix_bound`: any sample of x distinct low times in a window
  of length n on a translating suffix satisfies **8x ≤ 5n+8**.
* `Cover.period` and `covers`: the +8 is absent for a whole
  positive translating period.
* `price` and `additive`: the same slope is a uniform affine
  bound on all sources and all windows, with an existential
  additive constant. The explicit +8 applies only on a
  translating suffix. No sharpness or numerical J is claimed.

`greedy` covers from **any** start, including a non-low start.
Full chunks have lengths 1 through 17 and cost at most 5/8 of
their length. The only possible exact-price choices are AAB
and AAABAB, with A a low pair followed by a non-low and B a
low followed by a non-low. A forces a low at lag three. Each
B in the exact choices explicitly requires the next low at
lag two; otherwise include an additional missed position.
Four consecutive A and AAABAA are excluded geometrically.

`Cover.bound` only deletes a full chunk when it fits. For a
short remainder use the three- and eleven-position inequalities.
To remove an end correction over a whole period, repeat the
sample more times than the fixed correction before dividing.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveTurns` and its dependencies. Both modules are rebuilt
and all 17 theorem axiom reports compared exactly.

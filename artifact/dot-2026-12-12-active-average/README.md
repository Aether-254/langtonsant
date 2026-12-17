# The variational principle for uniform active-ink rates

Work in `LangtonsAnt.Bilateral.Active.Average`. For natural k,B,D,
`iff_price` equates two statements.

1. **Uniform rate.** For every natural H there is N such that on
   **every** initial state and every interval [b,b+n) with n≥N,
   every duplicate-free sample of z times with at most k active
   black sites satisfies H·D·z≤(H·B+1)·n. This is the upper rate B/D
   with vanishing slack for D>0; D=0 is vacuous.
2. **Immediate period prices.** Start at the origin headed north,
   with at most k initial black sites, all queried eventually.
   For every actual nonzero-drift translation from time zero of
   positive period P, every cap-k sample in [0,P) satisfies
   D·z≤B·P. There is no slack in this whole-period test.

A black site is active when it is queried now or later. The first
statement requires neither finite support nor a priori translation.
The second is a class of finite initial states, not a finite list
of states. Periods and coordinates in that test are unbounded.
`witness` extracts an actual finite translating violation if the
uniform rate fails. No assertion that a particular conjectural
rate holds without testing its period prices is made.

## Why the quantifiers are uniform

Necessity repeats any single period sample arbitrarily many times
and chooses H=P+1. The one-unit integer violation would exceed
the allowed per-period slack P. Conversely we induct on k. Prices
for the next cap also apply at the lower cap, since a smaller
sample and smaller initial stock qualify there. Choose a block
length L from the lower-cap uniform bound at slack index H.

The finite tree of ActiveWindow produces either a whole tape from
a finite list or finite-window transfer to a lower-cap source. A
fixed label that translates has some positive period. Equality of
the full read tape transfers that very period to an actual physical
translation, retaining nonzero drift although not necessarily the
same vector in the two coordinate frames. Choose N bounding one
such period for each translating label. This is existential and
depends on the finite roster, hence on H. It does **not** bound
periods of arbitrary translators.

Until the first cap-k time in the interval with a period ≤N, any
exact label among the samples is therefore pre-onset and cannot
repeat. All other samples are controlled in L-blocks by the lower
cap estimate. Starting at the split, even if unsampled, a genuine
period P≤N holds. Each full P-block starts at a low phase and the
normalized price applies after erasing unused marks, which preserves
all subsequent cap tests. The final remainder costs at most D·N in
the corresponding period estimate. These two parts yield a uniform
additive bound at the chosen slack; applying it at twice the slack
index absorbs its constant. No additive bound at the unrelaxed
endpoint or numerical universal period cutoff is claimed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveUniform` and its dependencies. Both modules are rebuilt and
all 25 theorem axiom reports compared exactly.

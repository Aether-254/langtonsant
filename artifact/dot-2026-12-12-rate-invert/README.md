# Inverting the aggregate stack deficit

Import `PassageFastBlocks` for all results. Namespace
`LangtonsAnt.FinitePassage`, plus `.Catalogue` and `.Span`.
Run `bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and an absolute
search path containing built `PassageExamples` and its dependencies.

## Smaller analytic thresholds

Write D(N,k) for the existing `deficit N k`, the triangularly weighted
sum of the first k branching bounds. For a ≥ 2,

    a^(2^(k−1)) ≤ N  ⇒  (a−2)·D(N,k) ≤ N.

This is `deficit_scale`. At one depth step we square a, so the cost
of all earlier levels can be absorbed in two units of the base.
Consequently N ≥ (8k+2)^(2^(k−1)) suffices for both

    4k·headLimit(N) ≤ N,       (4k−2)·axisLimit(N) ≤ N.

These are upper bounds on the existing integer optimizer, independent
of ant dynamics. The thresholds for k=3 and k=4 are 456,976 and
1,785,793,904,896. For comparison, the earlier one-sided
`chargeThreshold 4` was 664,755,987,758,715,062,125,461,567,954,763,776.

With L=floor(log₂ floor(log₂ N)), J=floor(log₂(floor(log₂ L)+3)),
the new threshold already fits at k=L−J when positive. Thus the
directional record coefficient improves from max(2L,4(L−J−2))
to max(2L,4(L−J)); the coefficient for joint expansion of the
two ends of an axis is max(2L,4(L−J)−2). Natural subtraction
is truncated. `sharp_records` and `Span.sharp_growth` apply these
bounds when a full translating block has not been witnessed by the
end of the observation.

## Aligned quiet windows

Fix an initial ink rectangle. A record event is an arrival expanding
the rectangle enlarged by all head positions to date. For B>0 take
k=floor((B+3)/2) and

    M = ceil((8k+2)^(2^(k−1)) / B).

`Span.tree_quiet`: in every window [T,T+B·M) of step indices, at
least one of its M aligned blocks of B steps is record-free, unless
a translating tail has been witnessed by T+B·M. The same implication
holds whenever 2·axisLimit(B·M)<M, which often yields much smaller
sufficient M. Conversely, if all those blocks have a record,
`Span.adaptive_blocks` gives the witness.

Kernel-checked scalar examples, with no claim of minimality:

    B           1  2   3    4      5        6            7               8
    M           5  9  61  281  44869  1032777  89635277293  44572186081217

For instance, `Span.quiet_four` gives an aligned quiet four-step block
in any 1124-step window without a witness by the end. No simulation
of windows of these lengths and no claim of universal translation
are involved.

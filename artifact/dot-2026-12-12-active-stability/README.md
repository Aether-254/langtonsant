# Stability and a positive gap at strict active-count rate jumps

Work in `LangtonsAnt.Bilateral.Active.Stability`. A hit at cap m
means that at most m currently black sites are queried now or
later. Suppose the optimal rates z/P at cap k and q/Q at cap k+1
satisfy zQ<qP. Put D=(Q+1)P. Then `unified` supplies N,L,C and
a finite list of normalized maximizing models at cap k+1. The
constants and the list precede the source, sample and deficit A.

For every optimum strictly between zero and one, `interior`
gives the same conclusions with some positive D by ActiveGrowth.

**Near-optimal windows.** On any source, consider a duplicate-free
sample of x hits in [b,b+n), with qn≤Qx+A. If

    n > L + D·A + N·(A+2C+1),

some i in that very sample satisfies i≤b+L+DA and translates from
i with a positive period at most N. Its whole subsequent read tape
equals one of the listed maximizing models. Those models are
finite, north-facing at the origin, with no unqueried ink. This
does not identify the whole infinite board. In the argument,
A+2C+1 complete periods fit after the selected hit. Each would
lose at least one in scaled score if the read tape were not
maximizing; the two residual pieces can earn at most C each.

**Uniform strict gap.** Let W=max(N,D)>0. For any positive
translating period R from zero of any nonmaximizing tape, every
sample of y cap-(k+1) hits in [0,R) satisfies

    R + W·Q·y ≤ W·q·R.

This is a positive gap of at least 1/(WQ), even when R itself is
unbounded or the start is not a hit. If the primitive period is
at most N, each copy makes a strict integral loss. Otherwise
repeating the sample L+1 times and using the onset bound would
force a short period on that same orbit if the loss were too
small. Nothing is asserted here at tied optimal rates.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveLaurels` and its dependencies. Both modules are rebuilt
and all 14 theorem axiom reports compared exactly.

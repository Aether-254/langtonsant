# Finite catalogue of all maximizing read tapes at a strict jump

In `LangtonsAnt.Bilateral.Active.Laurels`, `Wins` means a positive
translating period from zero admits a duplicate-free sample of
cap-k active timestamps attaining q/Q over that period. Neither
the sampled period nor its drift is fixed. Active sites here are
currently black and queried at a nonnegative lag. The initial time
need not itself be in the sample or meet the cap.

At a strict rate jump, take N from `Trigger.chase` at the new cap.
`dictionary` gives a finite list of at most 2^(N+1)−2 **whole**
read tapes. On any state, membership of its tape in that list is
equivalent to maximizing. All onset-zero maximizing tapes have
a positive period at most N. Repeat every nonempty bit word of
length at most N indefinitely, and restrict to tapes with actual
maximizing realizations. The bound counts repeats and unrealizable
words before restriction.

`names` restricts further to maximizing starts at which the cap is
already met. Their entire read tapes are exactly those of a finite
list of normalized maximizing models: north at the origin, finite
support of size at most the cap, no unqueried marks. The source
need not be finite. This is equality of read tapes, not of total
boards, positions, coordinates or absolute headings.

The cutoff and the filters are existential, not an algorithm for
deciding the property from a finite query window. No such
finiteness is claimed at a tie.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveTrigger` and its dependencies. Both modules are rebuilt
and all 13 theorem axiom reports compared exactly.

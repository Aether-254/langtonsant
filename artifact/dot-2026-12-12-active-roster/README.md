# A localized upper-density obstruction

Work in `LangtonsAnt.Bilateral.Active.Roster`. The initial board s
may be infinite. Assume **no physical translating suffix with positive
period and nonzero drift**. A mark is active at a snapshot if it is
black then and queried then or later. The square is centered at the
current head and includes its boundary (coordinate radius R).

## The finite local alternative

Consider all times with **at most one** active site outside the square,
without any global cap on active marks. `square_density` proves that
these times have zero upper Banach density under the local assumption

    every north-facing origin board with all black sites inside
    the radius-R square is eventually standard.

The assumption `Verified R` uses the explicit finite roster of masks
of this square. This packet does not certify any particular roster.
`obstruction` gives the precise converse implication from a failure
of that zero-density conclusion: one fixed normalized inner bitmap
must itself occur on a nonzero-upper-density subset of the indicated
times and its **literal** north-facing origin board must fail to be
eventually standard. `reduce` records the resulting finite-board,
bounded-radius counterexample. None of these hypotheses is asserted
to occur.

## Cap-based version

Separately, assume `Floor (m+1)`: every finite board that fails to
become standard has at least m+1 initially active marks. Then
`packed_density` gives zero upper Banach density for times with
at most m+1 active sites overall and at least m of them inside the
square. Here `physical_profile` proves that the normalized list counts
exactly the distinct physical sites. Only m-element literal masks
are needed in this specialization.

## Quantifiers

`ZeroDensity` means: for every integer H there is L such that in
**every** interval [b,b+n) with n≥L, any duplicate-free list of
qualifying times has length z satisfying H·z≤n. This is not eventual
absence. The proof first gets arbitrarily large eventual gaps within
one fixed profile by `Spacing.profile`. A counting argument converts
this to H·z≤n+C uniformly in b. A finite union over the full roster
then gives one bound for all intervals, even if the responsible
profile changes between windows.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveSpacing` and its dependencies. Both local modules are rebuilt
and all 24 theorem axiom reports compared exactly.

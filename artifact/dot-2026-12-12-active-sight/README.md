# Local recognition at the first saturated active cap

For a source, a mark at a given snapshot is active if it is black
then and queried at any nonnegative lag. All-low at cap K means
the complete active count never exceeds K. In
`LangtonsAnt.Bilateral.Active.Sight`, take K to be the **first**
cap with optimal active-hit rate one, as in ActiveThreshold.
There is no numerical identification of K or of the cutoffs below.

## A finite observed word

`recognize` gives a common M>0, lag L and period cutoff N.
For an actual read prefix of length n≥M, at every lag j<n count
the distinct sites black at j queried in the following
**min(M,n−j)** positions, beginning at j. Test that each count
is ≤K. This includes the last query using just one position.
`same_test` shows only the read word matters: the pose, total board
and unobserved future are not inputs to the result.

Success is equivalent to the **existence** of a source all-low
forever with these first n reads. There is a finite such source,
already translating from L with positive period ≤N. Every
all-low extension has the same entire read tape. This does not
identify total boards or assert that the original source will
itself follow the extension. The input prefix is assumed
realizable; this is not a test for arbitrary unvalidated bit lists.

For more detail, `checked_iff` selects a single crop at some
B≤t≤M. It retains ≤3B initial black marks, exactly those queried
before t, and agrees for **all n** reads, even when t<n. At a
sufficiently late next query a recent fully charged lag has already
spent its entire allowance. Hence the visible test enforces that
next read by ActiveSentry, including at the truncated right edge.

## What does identify the actual orbit

`rolling_iff` uses the M-position test at **every** lag j≥b,
without a finite end. This is equivalent to the actual source
being all-low from b on. Then `onset` supplies true translation
by b+L and a finite normalized representative for its whole
future pose path and read tape at that lag.

`none_below` excludes even long visibly low words below K,
with a separate finite lookahead for each smaller cap.
`visible_threshold` identifies K by visible-only tests.
All cutoff statements are existential, not effective bounds.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSentry` and its dependencies. Both modules are rebuilt
and all 18 theorem axiom reports compared exactly.

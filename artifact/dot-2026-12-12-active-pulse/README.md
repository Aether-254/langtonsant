# Uniform additive rate for pre-onset cap-two hits

In `LangtonsAnt.Bilateral.Active.Pulse`, fix T and U. Require
`Cadence.Marker T` (the first T blank reads differ from each
of their shifts by 1 through T), and `Ceiling T U`:

* For every **first** visit j<T on blank, placing the sole
  initial black site at the j-th blank position yields a standard
  tail starting no later than U. This includes the initial head.

Set D=T+1, M=D·(U+1) and C=D·T·(M+2705)+M. Then `endpoint` gives

    D·z ≤ n+C

for every board, heading, position and n-step interval, where z
counts any duplicate-free sample of **pre-onset** times with
at most two currently black sites queried now or later. Pre-onset
means the suffix at that time does not itself translate with some
positive period and nonzero drift. `endpoint_all` drops this
restriction for nontranslating or eventually standard sources.
The whole board may have infinite support.

`uniform` also gives existence of a common additive C from
`Cadence.Test T` alone. A numerical C needs a corresponding U;
the soundness argument does not assume an effective search
for upper bounds on arbitrary singleton recovery times.

## How each nonexceptional hit pays

Normalize the current state north at the origin. Compare to blank.
A hit that does not match T blank reads first diverges at a fresh
site p of blank with index <T. Mark p in a singleton template, and
compare again. Agreement forever or another divergence before
M+2704 gives a complete tape in the finite roster: for each of T
indices include its singleton and all M+2704 possible additions.
Both sites actually count, so a third addition under cap two is
impossible. Full tapes cannot recur before translation; counting
even duplicate or unneeded labels costs at most T·(M+2705).

In the other case the current orbit shadows its cleared singleton
template for at least M+2704 steps. At each lag j in [U,M) the
template translates from that phase and is eventually standard.
It has at least eleven active sites, all witnessed in its next
2704 queries: between two bracketing departures at most 26 copies
of the drift fit, with at least one beyond the active site.
Every such query is in the matching prefix, so no cap-two hit
fits at j. No read at or after a divergence is transferred.

Two T-blank starts are D-separated, independently of how many
marks are in the rest of the board. Their queried sites were
initially white. If their windows touch or overlap, every site
queried in the union must have been white at the earlier start:
either it was already queried during the first window or it was
unchanged when the second window began. This would extend the
blank comparison through both windows, violating the marker.

At any left boundary, if the next D positions have only blank-like
nonexceptional hits, charge at most one. Otherwise use the first
non-blank-like hit there. At most one earlier nonexceptional hit
fits, then at most U starting at that hit by silence. This pays
for the next M positions at rate 1/D. Iterate; an unfinished
final block adds at most M in weighted cost. Both constants are
independent of the source and the interval.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveWindow`, `ActiveAtlas` and their dependencies. Both
modules are rebuilt and all 28 theorem axiom reports compared exactly.

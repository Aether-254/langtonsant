# Positive density descends to a smaller immediate translator

Work in `LangtonsAnt.Bilateral.Active.Density`. Let a site be active
when it is black now and is queried now or later. Count the current
site if black. A low time for k has at most k such sites. The source
board may be arbitrary, including infinite.

## Statements

* `strict`: if the source has **no** nonzero translating suffix
  of positive period and its low times for m+1 have nonzero upper
  Banach density, there is a finite ant with **at most m initially
  black sites** translating from time **zero**.
* `exact_criterion`: an example with at most m initial black sites
  exists iff **some** source, not required to be nontranslating, has
  nonzero upper Banach density of low times for m.
* `criterion`: if no such example exists for m, then for any source
  nonzero upper Banach density of low times for m+1 is equivalent to
  having a low time for m+1 with a translating suffix from that time.

The immediate example is normalized to origin/north and has *no*
unused initial black sites. Its period is positive and its displacement
nonzero; neither standardness nor period 104 is assumed. Density means
uniformly over sliding windows as formalized by ActiveRoster, not
just cofinal occurrence. No individual example is ruled out here.

## Cofinal dense starts that survive compact selection

In `LangtonsAnt.Bilateral.Active.Surplus`, use the interval and
duplicate-free sampling conventions of ActiveRoster. For any time
predicate P with nonzero upper Banach density, `excess` and `rich` fix one H such
that for every starting threshold T and every requested length N there
is a start n≥T from which **every** nonempty prefix of length L≤N
contains z distinct hits with L≤H·z. The starts may vary with N; this
does not require a single infinite sequence of hits with bounded gaps.

The weighted version `select` preserves any fixed rational threshold:
if H·z−(R+1)·L has unbounded surplus over the sampled intervals, the
dense starts instead guarantee (R+1)·L≤H·z on all those prefixes.

`low s k n` means at most k black sites are used from time n onwards,
counting a black current head. No finiteness of s is required.
`choose` obtains one compact normalized patch of actual low snapshots
and a fixed H. For every N, **all sufficiently late selected starts**
satisfy those simultaneous density bounds up through N, against the
actual source. The patch retains its ordinary finite-window continuity
and escaping-active-site properties. This step alone makes no claim
about active counts on the limiting core.

## Why a whole cap disappears

Use the Surplus lemmas to retain one H and a cofinal compact patch on which
every desired prefix length L eventually sees z hits with H·z≥L.
For each fixed lag j after a selected start, **renormalize both
snapshots at that lag**. The limiting core has finite support and
hence some finite read deadline for all its then-active marks.
Their future use is certified by that much lookahead. The common
finite read prefix from compactness therefore puts every such mark
in the actual snapshot's normalized active set as well.
Nontranslation supplies at least one additional active site outside
their entire bounding square, for every sufficiently late timestamp.
This last site need not be identified between distinct lags.

`uniform` takes a common threshold over any finitely many lags.
Consequently every chosen dense prefix projects to one and the same
finite core with the active cap reduced by one. This gives all prefix
bounds on that core (`projects`), hence nonzero upper Banach density
there. Iterate while the source does not translate. Upon translation,
a low time occurs past onset; erasing all unused ink gives the claimed
finite immediate example. Conversely each whole translating period
returns to the same cap, proving positive density.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveRoster` and its dependencies. Both modules are rebuilt and
all 31 theorem axiom reports compared exactly.

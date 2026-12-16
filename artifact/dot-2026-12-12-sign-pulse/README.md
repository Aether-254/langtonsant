# The standard reset-delay profile and its derivative

Import `SignTracePulse`, namespace `LangtonsAnt.SignTrace.Pulse`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceDelta`, `OnsetTable` and their dependencies. The eight
local modules are rebuilt in a fresh folder and their axiom audit compared.
Verify with `sha256sum -c SHA256SUMS.txt`. The additional `OnsetTable` and
`OnsetTheory` sources are from the onset-pairs artifact, SHA-256:

```
67269c6fc42a79bf29a4f2dd1646425830a484186307ef8bc607066dcf5ef8f7  OnsetTable.lean
4b8e06879c31127008081aa7305730e19c7c06dbdf2b4e40a4cbebe10f2bb4cb  OnsetTheory.lean
```

## What is measured

Suppose the standard 104-read word begins at U with the standard physical
translation (`StandardHighwayFrom`). At absolute query t, reset the
reference to the **entire coloring at t**, before turning or flipping.
D(t) is one past the last query i≥t of any site *black at t*, or t for
no such query. The site need not be black at i. The relative delay is
L(t)=D(t)−t. Write i for (t−U) mod 104, even if t<U. Then

    D(t) = t + lag i,     lag i = cut i − i.

| i | 0…10 | 11…14 | 15 | 16…24 | 25…32 | 33 | 34 | 35…103 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| cut i | 183 | 182 | 183 | 184 | 185 | 285 | 286 | 287 |

This holds for every t≥U (`time`), and even earlier whenever a positive
physical translation already holds from t (`rewind`). It does not assume
finite support. For finite states with a certified reduced profile r,
from its least physical start r.u the reset affine onset and contact delay
are **both** L(t) (`entire`). The blank case `blank_edge` has U=10000 but
holds from t=9977, at which phase 81 gives L=206 and D=10183. This is a
consequence of the published blank clocks, not a new simulation.

## Exact signal

`spectrum` proves that every integer 153…252 except 172 occurs, and no
other value. The unique phase attaining 153 is 32. The relative signal
therefore has least positive period 104 on every suffix: `exact_period`
is an iff including lag zero. For **absolute** differences D(t+1)−D(t),
including the edge across a cycle boundary, `formula`, `histogram`,
`measured`, `edge_at` give:

* −1 at i=10;
* +100 at i=32;
* +1 at i=14,15,24,33,34;
* 0 at the other 97 phases.

These claims require the standard word. Neither every translating word
nor every 104-step translation is identified here with that word.

## Why the check covers infinity

`checked` verifies 104 reset snapshots of the finite guide and a barrier
on 104×4 published phase coordinates by kernel reduction. For all later
blocks the x coordinate forces the sentinel rank 288. Thus for every j≥182
the rank of the query point is at least min(j+1,288); this is *not* a
global bound on j. For phase i every black point has rank at most cut i,
which is strictly below 288, and the point at cut i−1 is black. This
proves the exact cutoff with no finite lookahead assumption. Two-time
readings then transfer from the guide via rotation, translation and
coupling on all queried sites, not equality of the inactive boards.

# Explicit interval bounds from the archived singleton sample

Work in `LangtonsAnt.Bilateral.Active.Tick`. As in ActivePulse,
cap k means at most k currently black sites queried now or later;
pre-onset excludes phases already translating from that moment
with positive period and nonzero drift. No source is assumed
finite. In any interval [b,b+n):

* `one` counts z cap-one hits on every orbit:
  z≤36+1+floor((n−1)/86) with natural subtraction and
  **86·z≤n+3181**.
* `before` counts z pre-onset cap-two hits:
  **86·z≤n+14492877724**. This is an additive term at the endpoint,
  independent of the orbit and interval. `two` counts all cap-two
  hits with this same bound on a nontranslating or eventually
  standard orbit. Neither constant is claimed small or sharp.

For nonstandard sources `nonstandard` bounds the total pre-onset
cap-one count by **2,180**. In particular `absent` gives this
bound on all cap-one hits of every nontranslating source. A
2,181st cap-one hit therefore forces eventual translation but
need not itself be a translating phase. On a nonstandard source
all short active labels would force standardness, so even before
onset distinct cap-one hits are 86-separated. `tight` gives
86·z≤n+85 in this case.

## Proven inputs and accounting

The 34 archived positive first-contact candidates in ActiveShort
are loaded as the original theorems; no additional initial-cell
replay is used. `wide`, `fast`, and `fast2` retain the actual entry
index already checked in each of the original Boolean predicates.
All 34 starts enter standard paths by 23,018. The origin as
sole initial mark takes one left turn, leaves a blank board
and so has a standard phase by 12,081. Together these are the
first 35 coordinates of the archived cover. This removes those
entries from nonstandard counterexample rosters, not timestamps
from an arbitrary sample.

The checked ActiveShort prefix covers all blank indices <85 by
these 35 coordinates and supplies the shift marker to 85.
Adding the empty label costs 36 in the cap-one spacing argument.
For cap two the ActivePulse ceiling is U=23,018, M=1979634.
The additive term is 86·85·(M+2705)+M. The estimates concern
arbitrary duplicate-free samples, not time bounds on last hits.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActivePulse`, `ActiveShort` and their dependencies. Both
modules are rebuilt and all 25 theorem axiom reports compared exactly.

# Black brackets at every sufficiently late cut

Import `SignTraceBridge`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Bridge`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`SignTraceLocal`, `ActiveFocus` and their dependencies. Seven local
modules are rebuilt in a fresh directory and their axiom audit compared.
Verify with `sha256sum -c SHA256SUMS.txt`. Published `ActiveFocus.lean`
(source SHA256 7d0ace3f6c221cdff31b1fc7abc374be73905e3c3c054ab94aef2580d9c748b6)
provides the normalized bitmap/tape codes, `distant` and `deadline`.

## Site and time conventions

x(i) is the site queried at i; the snapshot at cut n is **before** query n.
`Span s n i j` means consecutive visits i<j **to one site**, not
consecutive timesteps, with i<n≤j and that site's bit black at n. The
read is white at i and black at j; the bit stays black on snapshots
i+1,…,j and is white again at j+1. The bracket is unique given its site
and cut (`Span.unique`).

`Supply` means only finitely many initially black sites are ever
queried; this is exactly `Delta.ActiveFinite`, weaker than finite support.
Fix **any** earliest allowed prior visit T. There is some N such that
every black site at T used at or after T is queried in [T,T+N)
(`Soon (run s T) N`). Then at every n≥T+N, each black site used at or
after n has a prior visit in [T,n) (`prior`), hence a unique Span with
i≥T (`exactly`). No individual site's transience is assumed. N is a
first-use horizon, not a last-contact bound.

## Two obstructions and their exceptional cuts

* `Far s T R n` asks for such a Span with i≥T and its site **outside**
  the closed square of radius R centered at x(n). Alternating axes
  force i+2R<n and n+2R<j; the mod-four return clock gives j−i≥4(R+1).
* `Wide s T a b n` asks only for i≥T, i+a<n and n+b<j. For n≥T+N+a
  its absence is exactly `Soon (run s (n−a)) (a+b+1)`: the checked
  query window is [n−a,n+b+1), including n+b (`time_iff`).
* With Supply, absence of **any positive** translating period (`¬Moves`)
  is equivalent to Far at every sufficiently late cut, for each fixed
  R. It is also equivalent to Wide with a=b=R at every sufficiently
  late cut, for each fixed R (`spatial_at`, `symmetric`). Neither uses
  a Hamming stability hypothesis. The site can depend on the cut.
* On a nontranslating orbit, among distinct cuts n≥T+N there are at
  most 2^((2R+1)^2) failures of Far (`spatial_cost`). Among distinct
  n≥T+N+a there are at most 2^(a+b+1) failures of Wide
  (`temporal_cost`). These are counts, not bounds on the latest
  exception. The temporal bound does not require spatial distance.

## Persistent phases

For P>0 suppose each fixed horizon of the moving reset metric is
eventually P-periodic (`Stable`); its start may depend on the horizon.
With Supply, failure of a P-translation then excludes every positive
period. For each T and R, **every** sufficiently late cut has a Far
bracket with the stated strict margins and length, from a terminal
to an initial phase of the persistent line order (`Link`, `exposed`,
`finite`). The phases need not be fixed across cuts. These brackets
are not asserted to split upon shifting by P. No unconditional
stabilization or highway claim is made.

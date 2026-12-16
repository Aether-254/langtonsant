# Exact score equality through three revisits

Import `SnowRoster`. Count queries on [0,n): V counts distinct sites,
W counts those initially white. Thus n−V counts revisit **times**.

`LangtonsAnt.Oblique.Clock.Snow.Crest.all_iff` describes all triples
(n,V,W) for which some initial board satisfies both

    10 W + V = 7 n + 23,    n − V ≤ 3.

There are exactly two lists:

    (11+5k, 10+5k,  9+3k),   k=0,…,5   (one revisit),
    (19+5k, 16+5k, 14+3k),   k=0,…,6   (three revisits).

These lists are unchanged for duplicate-free finite starts having
exactly V−W initial marks (`finite_iff`). The largest n with at most
one revisit is 36; with at most three it is 49. Both are attained.

## Verification and count consequences

`SnowThree` reuses the tight-edge soundness of `SnowOne` with fuel
50 and three allowed revisits. The 50th query is at index 49.
`checked50` excludes every such tight prefix. Its twelve subtree
reductions are independent kernel checks; typed applications of
`viaEdge`, `both` and `forced` compose them at the actual scan root.
The one-revisit 40-query check, integrality and the separate
8W≤5n+17 bound then give the exact lists. The constructive direction
uses the previously proved straight and terminal turning witnesses.

In the 7/11 finite-count problem the offset k records

    n + 11 k = 8 B + 3,    V + 7 k = 6 B + 4,

where B is the exact initial black count. `Offsets.third_gap`
implies B≥2k+3 when k≥7, **not** a converse. `Offsets.sixteen`
gives the full list of maximizing pairs for 1≤B≤16: k≤5 with
2k<B, or k=6 with B≥14. No claim is made for first realization
of k≥7.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.

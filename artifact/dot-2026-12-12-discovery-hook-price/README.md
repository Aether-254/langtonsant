# Exact discovery prices through fifteen initial marks

Import `SnowHookPrice`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Helix`.
Let V count distinct sites queried at times [0,n). The initial
board is finite with exactly B distinct black sites.

## The complete price formula

For q>0, p/q≥3/5 and 0≤B≤15, `price15` gives the least natural C
such that qV ≤ pn+C on every such board and horizon.
It is `adjusted B p q`: take the maximum of zero and the scores
qV−pn of the following vertices, listed as (n,V).

* B=0: (8,7), (4,4).
* B=1,…,13 or 15: use the discovery-helix formula:
  (8B+3,6B+4), (8B+3−11k,6B+4−7k), (z,z), with
  k=min(5,floor((B−1)/2)) for B≤13 and k=6 for B=15,
  z=floor((5B+10)/2).
* B=14: (115,88), (49,46), **(43,42), (39,39)**.
  The last two points replace the unattainable (40,40).
  The first is a one-return hook; the second is all fresh.

`diagonal15` gives the exact longest all-fresh prefix: 4 at
zero marks, 39 at fourteen, and floor((5B+10)/2) otherwise.

## Fourteen-mark contacts

`Fourteen.walls` combines 3V ≤ 2n+40 and V≤n with the
exclusion of (40,40). This gives 4V ≤ 3n+39, with equality
at exactly (39,39) or (43,42) among realizable pairs.
`Fourteen.ties` and `Fourteen.last_pairs` identify (43,42)
as the sole maximizing pair strictly between 2/3 and 3/4,
both pairs at 3/4, and just (39,39) strictly between 3/4 and 1.

At exactly 2/3 the lower supporting-line test still requires
realizability. `return_face` proves the one-return contact
(z+3,z+2) is realized at B=4,6,8,10,12,13,14,15. It does not
settle all intermediate pairs on that face.

Run `bash check.sh` for the manifest, strict Lean replay and audit.

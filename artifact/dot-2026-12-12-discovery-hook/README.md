# Rewinding a right-right-right-left opening

Import `SnowHook`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook`.

For B,D natural with D≥7 and D² ≤ 8(B+1) + 2D,
`one` gives a duplicate-free finite initial list of exactly
B black sites and

    V=2(B+1)+D distinct sites in V+1 queries.

There is exactly one repeat. The site of query zero is queried again
at t=4; it is first read white, then black. The statement is about
[0,V+1), not the position after those queries.

## Why the rewind works

In the balanced two-arm witness for B+1 marks and V queries, the
larger half-coil index is at least two when D≥7. Its first four
observations are RRRL, by the preserved first pair of each new side.
The site at t=3 is initially black and sits immediately behind the
starting head. Erase that single mark and start one step earlier
on the erased site. The very first update restores the old initial
state exactly, including its full board and direction. This gives
a direct physical construction and reuses the original visited set;
no read tape is supplied to the running ant.

`short` specializes the witness to
V=floor((5B+10)/2)+2 for every 4≤B≤15, and also B=17.
This is a lower construction, not an upper bound in that range.

Run `bash check.sh` for the manifest, strict Lean replay and audit.

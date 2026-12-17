# Three obstructions to consecutive exact 5/8 chunks

At the least translating cap J, write A for a low pair and B for
a low, non-low and next low at lag two. A advances three times
and B advances twice. Define E=AAB (8 positions) and F=AAABAB
(16 positions), with the final B's next low always required.

`LangtonsAnt.Bilateral.Active.TurnsDeep` uses the four possible
headings symbolically. E reverses heading and moves four steps
backward; F preserves heading and moves two steps forward. On an
immediately translating orbit with positive period:

* EE returns to its initial cell after 16 moves.
* FAAA returns to its initial cell at lag 24, excluding FF too.
* FEA contacts F's internal lag-11 cell at lag 27.

These are all forbidden by the terminal first white of an A.
In particular, the guaranteed low at lag 24 after FE must be
isolated. There is no classification of all feasible chunks.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSpiralFive` and its dependencies. Both modules are rebuilt
and all 13 theorem axiom reports compared exactly.

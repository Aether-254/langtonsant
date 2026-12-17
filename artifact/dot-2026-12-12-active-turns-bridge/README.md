# Three more minimal-cap forbidden continuations

Assume an immediate positive-period translation and the **least**
translating cap J. A low snapshot has ≤J active marks. Write A
for a low pair, advancing three; B for an isolated low with an
actual next low two positions later. E=AAB, F=AAABAB, G=AAABB.

`LangtonsAnt.Bilateral.Active.TurnsBridge` proves these contacts:

* FABA would revisit the lag-3 cell at lag 23.
* GAA forces another low at lag 19, so the next move is white
  and the initial cell would be revisited at lag 20.
* FEBAA would revisit the lag-11 cell at lag 31.

Each violated cell is the first departure of a low pair and
cannot be queried again. No other classifications are assumed.
`fork` separates the miss after a final isolated low from the
case where a true B and another isolated low are guaranteed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSpiralRate` and its dependencies. Both modules are rebuilt
and all 10 theorem axiom reports compared exactly.

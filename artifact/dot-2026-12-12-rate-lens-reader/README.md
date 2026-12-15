# Decoding a record panel from 100 Hamming scores

Import `RibbonLensReader`; namespace `LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens`.
This extends `RibbonLens`, without a numerical Routes or Plans
certificate.

```lean
decode (n : Nat) (e : Fin 100 → Nat) : Option (Array Bool)
```

At index p, e(p) must count mismatches of the **entire n-bit
window** against the phase-94 pulse starting at offset p. The
phases are exactly 0..99. This does not use 100 sampled bits.

* `decode_none`: the decoder rejects lengths above 104. For n≤104
  it returns none precisely when the scores cannot be realized
  by **any binary word** of that length.
* `decode_sound`: success returns exactly n bits and reproduces
  all supplied scores. It does not certify physical realizability.
* `decode_binary`: genuine inputs of length ≤101 always recover
  the original word. For general binary words of lengths 102..104
  there can be multiple preimages; the code returns the first
  compatible candidate, not a uniqueness declaration.
* `decode_panel` and `decode_panel_iff`: for n≤104, the 100 whole-panel
  Hamming scores of any physical reference with `InkRectangle`
  recover **its exact historical record bits**. No board, heading,
  read color, or future trajectory is reconstructed.

The sum of the 25 known class-zero scores plus marks(100,n)−n is
23 times the population plus twice the overlap at phase 100. The
overlap is at most four; division by 23 therefore recovers the
population. Class totals give the four missing scores. Two arrays
cache the 104 four-tap and 104 sliding box values; the second is
obtained via the cyclic Bézout identity. Telescoping box differences
reduces the binary inversion to 16 possible first quadruples.

Run `./check.sh` with the search path for `RibbonLens` and its imports.
Each module is rebuilt in a fresh directory and its axiom report
compared with the supplied audit.

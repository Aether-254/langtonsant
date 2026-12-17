# Sharp local recognition of the entire standard atlas

Import `LocalityFault` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality`).
Replay with `bash check.sh PATH` supplying **FocusDecode** and its
dependencies. No enumeration or concrete ant run is needed.

The atlas contains 313 infinite words including silence. A target
factor is *allowed* if it equals a prefix of some atlas word. The
identity of that word may vary with each tested factor.

* `extend` and `interval`: on any interval of ≥101 symbols,
  global agreement with one atlas word is equivalent to legality of
  all contained 101-symbol windows. Indeed the next panel has a
  100-symbol overlap, and the shift of any atlas word (including
  silence) is in the atlas. The earlier 100-bit uniqueness theorem
  therefore fixes the next symbol.
* `local_threshold`: for all infinite Boolean targets, legality of
  every length-n factor is equivalent to atlas membership **iff
  n≥101**. This threshold is sharp even restricting to targets
  with period 208. The symbolic splice alternates 104-symbol pieces
  from the two 99-prefix twins. Every window of length 100 is
  allowed, including at the seams, while offsets 99 and 203 disagree.
  The splice is a comparison word, not a claimed ant trajectory.
* `check` is executable on a list of bits. It decodes the first
  hundred and validates the full 101; all wrong lengths fail.
  `runCheck w b k` performs k+1 overlapping checks and recognizes
  exactly the legal interval [b,b+k+101). For a q-periodic target
  with q>0, `cyclic_iff` reduces membership to q such tests,
  covering q+100 departures. This is not a minimal test-count claim.
* `fault_of_return`: given a length L in which every 101-factor
  reappears, a rejected global word has a whole failed test in every
  L-window. For q-periodic targets, L=q+100 works.

This recognizes the periodic varying-observer limits of a standard
highway. An arbitrary raw observation window is not promised to
belong to this atlas.

# A finite sparse code and zero entropy for the enclosure signal

Import `RecordEntropy`; namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` under Lean 4.36.0 with an absolute
search path containing `RecordDictionary` and its dependencies.

For any n-bit word with E ones and any q≥0, the encoded length is at
most floor(n/2^q)+(q+1)E. A full run of 2^q pending zeroes costs one
flag; each one costs a different flag plus q bits for the pending
zero count. The last partial run is implicit in n. `decode_padded`
checks round trips even with arbitrary trailing zero padding.
Enumerating all D-bit strings and decoding them gives a catalogue of
size 2^D covering all words whose encoding has length at most D.
The catalogue may contain duplicates and unrealized candidates.

Fix a rectangle covering the initial ink and let a one denote an
arrival expanding any side of the historical enclosure.

* `dictionary_trigger`: if the n-word starting at t lies outside the
  catalogue with D=floor(n/2^q)+(q+1)floor(2n/recordCharge(n)), for
  positive charge, a physical translating block with read equality
  has already completed one period by t+n.
* `universal_dictionary`: for each k>0 and n large enough, one list of
  2^floor(n/k) candidates covers all windows **before such a witness**,
  simultaneously for all seeds, rectangles and starting times. A
  sufficient n is 2^(2^(2k(q+1))) where q=floor(log₂(2k−1))+1.
* `zero_entropy`: for any single fixed signal, including trajectories
  which translate, the maximum number p of distinct n-factors satisfies
  p^k≤2^n for all sufficiently large n, for every k. This follows from
  the uniform pre-witness bound or, after translation, the bounded
  dictionary theorem. No real numbers or asymptotic conventions are
  needed.

This concerns the one-bit record signal, not the full turn sequence
or board. It does not establish universal eventual translation.

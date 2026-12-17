# A finite dictionary for unrestricted binary inputs

Use the **first** cap K having optimal active-hit rate one.
An active mark is a site black now and queried now or later;
all-low means at most K such marks at every snapshot.

`LangtonsAnt.Bilateral.Active.Lexicon.dictionary` gives B>0 and a
list of at most 2^B binary words of length B+1. For **arbitrary**
bits, not assuming ant realizability:

* For n>B, a length-n word extends to the read tape of an all-low
  source iff every consecutive B+1 bits are listed. For 0≤n≤B
  use membership among the length-n prefixes of listed words.
* A one-sided infinite stream itself is such a tape iff all its
  length-(B+1) factors are listed. One extending source suffices.
* B bits already identify the entire extending tape whenever it
  exists (`same`). This is uniqueness of the tape among all-low
  extensions, not uniqueness of the initial board, and not a claim
  that every physical realization of a finite match is all-low.

The list comes from a single roster of normalized finite-board
models with all initial ink active, ≤K initial marks and translation
at a common lag L with positive period ≤N. It represents every
all-low read tape, even one from an infinite initial board.
`chain` identifies the shifted first candidate and each next window
candidate at exactly B common reads, including the last window.

This is an existence theorem, not an effective computation of K,
B, the roster or the dictionary. The finite input is expressed by
the first n bits of a function; its later values are irrelevant.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveSight` and its dependencies. Both modules are rebuilt
and all 16 theorem axiom reports compared exactly.

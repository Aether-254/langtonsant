# Causal omission of the turn immediately before each internal post

Entry point `import TurnPrefix`. Namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal`.
Use `bash check.sh PATH` with **PunchTime** and dependencies.
Symbolic proof only. No mask instances or numerical tables are searched.

Fix a normalized eastern rail and the preceding notation L=2p,
D=gaps p a and M=2(p−a)D. The original transcript contains the read
colors of departures 0,...,M−1. In addition to the two forced white
reads at jL,jL+1 (0≤j<D), delete the D−1 positions

    L−1,  2L−1,  ...,  (D−1)L−1.

All counts are natural numbers. For D≤1 this new set is empty;
otherwise its earliest element is L−1 (`earliest`). `slots` proves
all deleted positions are distinct and in range. There is no deletion
of a prehistory bit at −1 and no dependence on a previous board.

## Reconstruction and uniqueness

At the erased turn n, the motion at n+1 faces east by the rail post.
The heading at n follows from the start heading east and the reads
strictly before n. At most one read bit can turn that heading east;
`eastBit` is true iff the black turn does. We do **not** assert that
the bit is constant, or that an arbitrary guessed heading can reach east.
`strict_past` proves that two rails agreeing at just the retained times
strictly before n agree at n; `prefix_unique` also recovers intermediate
headings and the whole prefix.

`restore` consumes the retained bits in increasing time order while
updating the heading. It inserts the old white pair or computes a turn
without consuming an input bit at the omitted positions. `recovers`
restores the exact M queried colors of a truthful rail, `copy` gives an
actual finite seed whose trajectory agrees up to translation, and
`same_future` gives equality of all future reads for equal rail codes.
`inverse` and `injective` concern bounded compressed indices and the
expanded *transcripts*, not distinct physical boards or valid rails for
every bit string.

## Counts

The new exponent is M−2D−(D−1), so the count `size p a` saves another
factor 2^(D−1) relative to Punch, and a factor 2^(2D+(D−1)) relative
to the original 2^M. For 0<a and 21a≤p this is at least 2^29 =
536,870,912. These factors concern candidate counts only. As prepost
turns are not forced white, the proved bound on initial black entries
remains M−2D (`ink`). This packet builds the code and physical transfer;
it does not replace the earlier solver automatically.

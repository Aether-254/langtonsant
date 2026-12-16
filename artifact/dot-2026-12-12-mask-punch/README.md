# Puncturing the two forced white reads at every normalized post

Entry point `import PunchGain`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch`.
Use `bash check.sh PATH` with **NameTriangle** and dependencies.
This is a symbolic proof, not a concrete mask search or runtime benchmark.

## Exact count

As in the weighted solver, use the literal primitive mask m=shrink l.
Let q₀=|m|, L=2p its shortest even stride and a its heavier marked
parity count. Set D=ceil(floor((p−a)/2)/a) for a>0, M=2(p−a)D and
N=2^M. The proof uses natural division and subtraction throughout.

A normalized eastern rail faces east at departures jL and the entire
eastern half-plane, including its current column, is then white.
The first white turn moves vertically to a different cell in that
column, which is still white on the next read. For every j<D both
jL and jL+1 are in [0,M); all 2D indices are distinct (`holes_spec`).
The pair is forced at **every** rail post, including after a shift by
arbitrarily many strides (`post_pair`, `every_launch`). This is not
assumed about a random candidate outside the certified normalization.

The remaining ordered coordinates have exact length

    M′ = M−2D = 2(p−a−1)D,     N′ = 2^M′,     N′·4^D = N.

Every marked input passing the two parity price tests has 21a≤p and
a>0. Hence D≥10 and the candidate count falls by a factor **at least
1,048,576** (`guarded`). This compares index-space bounds, not measured
work, and does not assert an injective representation of boards.

## Replay and completeness

* `tag` packs the free reads of a length-M name. `tag_eq` recovers
  equality on the whole window for two rails. `pump` finds a physical
  return after i strides of period k strides with i+k≤N′.
* `fill` reinserts false at the omitted indices. `inflate` turns a
  compressed index into an original transcript index. `recovers`
  reconstructs the exact queried sequence of a rail. Its finite seed
  copies the entire trajectory up to translation, and every expanded
  seed has at most M′ initial black entries (`ink_bound`).
* `thin m` enumerates the N′ compressed indices and returns successful
  pairs using the **original expanded** index and its stride k.
  Choosing the proper launch residue preserves the exact read phase
  at the candidate stamp. `words_iff`, `periods_iff` and `occurs_iff`
  certify the original joint words, least physical periods and global
  occurrence, including repeated input lists.

## Consequences

`compressed_total` proves the sum of the distinct attainable least
physical periods is at most q₀·N′. Their number t satisfies
t(t+1)≤2N′ when q₀ is even and ≤N′ when odd (`compressed_count`, for
nonempty l). Every successful pair from the earlier unpunctured pool
for m already obeys k≤N′ or k≤floor(N′/2), respectively (`hit_limit`).
The limit is a theorem in this packet; the implementation of `thin`
still uses the earlier first-hit routine for its **inner** test. Only
the outer transcript index space is changed here.

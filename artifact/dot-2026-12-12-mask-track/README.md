# An exact physical one-stride graph for normalized eastern rails

Entry point `import TrackFirst`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track`.
Run `bash check.sh PATH` with **BrightOdd** and dependencies.
No graph instance is enumerated. This is a raw graph, not a claim
that every physical orbit on it has any specified record pattern.

## The local rule

Fix stride L=2p, east gain a and M=window p a. A vertex r names a seed
whose initial M reads, packed low bit first, equal r. Thus r<2^M.
`hop p a` is a deterministic partial successor:
* Reject noncanonical names or nonpositive L,a. Require east heading
  and a fresh eastern half-plane at times 0 and L, including the entire
  column through each head. Require x(L)=x(0)+a.
* Check x(M+j)≥x(0) for j=0,...,L−1.
* Compute the candidate z from the M reads at times L,...,L+M−1 on
  this seed. Return z only if it too is canonical. This proves the
  direct M-read overlap of the next seed against the predecessor.

The edge uses a finite seed and state horizons through at most M+L,
not an unknown multiple of L. Every actual Rail follows this graph
from all of its stride samples (`follows`); no bit mask is needed.

## Why local overlap is enough here

`Route.glue` treats an arbitrary infinite chain of the checked links.
At time zero of an edge's comparison, the next seed and the preceding
seed advanced by L agree after translation on the entire closed eastern
half-plane from the next seed's starting column. During the first M
reads, explicit overlap keeps their turns and flips synchronized.
At each later time the corresponding heads are on or east of the
original cuts. This is the finite guard for M≤n<M+L and follows at
n≥M+L from the next link at n−L and positive east advance. Strong
induction proves that the guide, guard and matching reads all persist;
there is no unguarded extrapolation of overlap. In particular, x equal
to the cut is covered; any unaccounted-for ink stays strictly west.

`Route.posts` transports freshness at all sampled times, not just the
poses. `path_iff` proves both directions: infinite paths are exactly the
canonical code sequences of real rails. Every vertex of such a path
is itself a rail seed.

## Returns and their precise period meaning

* `Path.period`: at any k, returning to the initial vertex is equivalent
  to the seed's reads repeating from zero with period Lk. A positive
  return proves the independent full physical test `Pass` by `Path.pass`.
* `Path.first_iff`: for any source aligned to the initial seed from U,
  first positive return k is equivalent to translation from U at Lk
  and no smaller positive stride multiple translating even later. A
  raw path alone need not exclude periods not divisible by L.
* `Path.marked` and `actual_launch` handle an actually supplied primitive
  record mask m and L=2·half |m|. Every possible eventual period must
  then be stride-aligned. First positive return k is **equivalent** to
  physical translation of the original trajectory at that launch U
  together with genuine least eventual physical period Lk. Merely having
  a least eventual period does not suffice if its motion starts later.

A cycle here is physical. A proposed literal record mask on such a
cycle still needs its own validation and alignment.

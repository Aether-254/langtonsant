# Exact labeled circuits on a compressed deterministic graph

Entry point `import SpindleUnique`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle`.
Use `bash check.sh PATH` with **TrackFirst** and dependencies.
Only symbolic work is replayed. No concrete graph is explored.

## Partial transition, first return and exclusion

For a list l put m=shrink l, p=half |m|, L=2p, d=anchor m,
a=fee m, M=window p a and C=Bright.card m. The vertices are **compressed**
indices z<C. `body m z` denotes the physical seed of its expanded
transcript. `advance m z` re-encodes the seed's first M reads and requires
the result to be z. The next compressed index is computed from the M
reads at time L. The raw partial successor `Track.hop` must return exactly
its expansion. Thus the entire local test requires only the two seed
names, local physical guards and horizons through M+L, not a period.

`closed` bounds both endpoints of every defined edge. `Circuit` means
**first positive return** at k iterations of the partial map. The
finite walk and infinite path formulations agree (`circuit_iff`).
`graph_test` proves every such circuit gives both the exact first
matching physical name and the full physical return `Pass`. The
local guard used by Track cannot be omitted from this inference.
There is no record-mask conclusion from a physical circuit alone.

A natural-number rank decreasing strictly on all defined edges rules
out occurrence (`excludes`), by the true-path theorem. `rank` shows
that absence of **all graph loops** is equivalent to a bounded such
certificate, supplied by truncated path length. This equivalence
concerns the graph alone. An unlabelled loop could fail the mask test;
absence of the mask is not asserted equivalent to acyclicity.

## Authentic trajectories

A legitimate view with nonempty literal mask m from T determines all
compressed vertices at normalized launches U=T+d+1+L(p+i), i≥0.
After normalization to the east at the selected launch direction,
`east_path` proves every edge along this sequence is defined. The proof
uses the actual mask, not a claim that every raw rail survives the
compression. Four rotations suffice to prove `necessary` on arbitrary
realizations.

`actual_first` is a two-way result at every one of these U for primitive
m. First graph return k at that vertex is equivalent to translation of
the original source at U with P=Lk **and** P being its true least
eventual translating period, allowing competitors with later starts.

## Label validation and exact global accounting

`Accept m z k` requires a first circuit return, a marked mask and the
independent `seen` test of real records and displacement mass on the
seed's tight box at departures [P,2P). The actual orbit, including
states through 2P, is used for this test. `actual_accept` proves that
it loses none of the genuine returns in the preceding equivalence.

For m=shrink l, `Accept.sound` gives the literal input l, even when
nonprimitive, at departures starting at E=P+L−d−1. The seed translates
from state 0 with least physical and read period P. `Accept.bounds`
proves z<C and 0<k≤H, where H=C for even |m| and floor(C/2) otherwise.

* `occurs_iff`: mask occurrence iff there is an accepted pair.
* `with_iff`: attainable true least period P iff an accepted pair
  has Lk=P.
* `joint_iff`, `unique`: each ordered primitive read root at the
  given mask phase comes from **exactly one** accepted pair, whose
  `label` is the length-P read block at E. The proof uses the launch
  residue to preserve phase; equality of labels forces equality of
  the entire read futures by periodicity, so the self-encoding test
  identifies the compressed vertices. This does not give uniqueness
  of arbitrary initial boards or physical origins.

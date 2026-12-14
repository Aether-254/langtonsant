# Finite primitive catalogue at one observation horizon

With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` using an absolute
search path containing `FoldBitSample.olean` and its dependencies.
The script strictly rebuilds all eight local modules in a fresh
directory and compares the axiom reports.

In `LangtonsAnt.FreshPieces.Fold`, the function `catalogue B` has
**no input period, drift, or strip**. It is a finite list of triples:
a short representative, primitive displacement, and primitive time.
Different representatives can record the same cyclic class.

* `catalogue_iff` characterizes the entries exactly. The signature
  must be short, pass the original FIFO test, have no positive shorter
  translation even with a later start, and have exact horizon ≤ B.
* `catalogue_exact`: a signature passes the FIFO test within horizon B
  iff it belongs to the phase orbit of a catalogue entry and its
  displacement and time are a positive multiple of that entry.
* `catalogue_find` gives the corresponding equivalence for every
  bit-backed graph traversal, at any length.

## Why the bounds are independent of period

Let D = floor((B+2)/4). An actual launch returning within B steps
cannot visit x=D: reaching that peak and returning costs at least
4D+2. Consequently after D live transitions the preparation ledger
contributes no arrivals at the new cut. The terminal walk, of length
at most BD, supplies the entire chronological list.

Reaching that cut costs at least 2D steps. Consecutive east arrivals
there change height by an even integer Δ and require at least
4·max(1,|Δ|/2) steps. Therefore the sum of these weights, including
the change from the implicit first zero, is at most
floor((B−2)D/4). The generator `menus` uses this budget directly.
`circuit_pool` and `horizon_pool` cover every phase of every cycle.

For a width-m orbit the sum of list lengths is (P−2m)/4, and P≤Bm.
Let K = floor((B−2)/4)+1. Lists shorter than K occur among `starts B`.
On a primitive orbit each is used at most once. Summing their possible
deficits K−length gives the reservoir R. Thus

    m ≤ capacity B = floor(4R/(4K+2−B)),    P ≤ B·capacity B.

`primitive_capacity` and `primitive_period` prove these bounds.
`lookup_iff` recovers the primitive generator by the first success.

The catalogue is an exact finite characterization, not a claim that
large instances are practical to enumerate. It covers a bounded
observation horizon, not all trajectories at once.

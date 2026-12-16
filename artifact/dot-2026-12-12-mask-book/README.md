# A finite codebook interface and its causal instance

Entry point `import BookCausal`; inside
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch`, see
`Book` for abstract results and `Causal.book` for an executable instance.
Use `bash check.sh PATH` with **TurnPrefix** and dependencies.
This package performs a symbolic replay only.

## Obligations

For a mask m write q₀=|m|, p=half q₀, L=2p, d=anchor m, a=fee m,
D=gaps p a, M=2(p−a)D and N=2^M. The abstract book b supplies C=b.card m,
C≤N, and a decoder z↦r=b.decode m z sending every z<C into r<N.
The one physical obligation is `represent`: at every launch

    U=T+d+1+L(p+i),    i≥0,

of a legitimate view with a nonempty mask m from T, if the state at U
is an eastern Rail with parameters p,a, some z<C gives a physical Copy
of that state by the corresponding expanded seed. No inverse or selected
encoder is required. Neither all expanded indices being valid rails nor
all valid seeds being represented is assumed.

## What every book yields

For a supplied list l use m=shrink l, preserving its literal phase.
`b.scan l` tests z=0,...,C−1 after the mask and parity guards. It takes
only the first positive match through H=b.ceiling m (C if q₀ even,
floor(C/2) if odd), then the same physical and mask tests as before.
`b.scan_eq` proves ordered list equality with `b.stock m`, the full-length
inner scan over the same decoded indices. No search horizon is required
for the user-supplied trajectory. The per-index test still compares
length-M windows and uses states through at most max(LH+M,2LH).

* `b.readWords_iff` and `b.times_iff` give exactly the paired ordered
  primitive reads and attainable least physical periods. The existential
  proof chooses the launch residue to preserve phase, rotating the source
  only to normalize its heading.
* `b.total` and `b.triangular` bound the sum of distinct least periods by
  q₀C, and t(t+1) for their number t by 2C if q₀ even and C otherwise
  (nonempty input). `b.all_hits` limits every successful stride in the full
  original pool to H, not only those decoded by the book.
* `b.find_iff` is the global mask occurrence decision. `b.witness` proves
  all scanned pairs (expanded r,k) provide a translating seed of true
  least period Lk from time 0 and literal mask l from Lk+L−d−1. The seed
  uses its own tight initial rectangle.

## Original source, not just an output seed

For **any** legitimate v having nonempty mask l from T, `b.source` proves
that some (r,k) in `b.scan l` has 0<k≤H and some i+k≤C with

    P=Lk,  U=T+d+1+L(p+i),  B=L(p+C),
    T≤U≤T+B,    U+P≤T+d+1+B.

The original v.s translates from U with its own displacement; the reads
starting there agree with the seed starting at 0. Eventual physical
and read periods, allowing still later onsets, are both exactly the
multiples of P. To force a return by this horizon, `b.collision` chooses
one representative per normalized launch, repeats a code among the first
C+1 launches and identifies the complete future reads through that
common copy. The first match on this index can only shorten the period.
Rotations transfer read alignment back to the source. No earliest onset,
H bound on i+k, or assertion that the particular pair is first in the
search order is made.

## Causal instance

For `Causal.book` use C=2^(M−2D−(D−1)), exactly another factor 2^(D−1)
smaller than the forced-white-only count. Guarded inputs save factors
at least 512 over that count and 536,870,912 over N. This is about
candidate counts, not measured runtime. `Causal.improves` proves the
strictly smaller real-source deadline and inner cutoff for every
occurring m. Use `Causal.book.source` with the preceding source hypotheses.

`Causal.complete`, `Causal.full_words`, `Causal.full_times` and
`Causal.result` give the executable first witness, ordered read and
period conclusions. The ink bound for every surviving seed remains
M−2D; the extra deleted turns are causal, not necessarily white.

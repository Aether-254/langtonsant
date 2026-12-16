# A smaller global mask solver weighted by the denser marked parity

Entry point `import StrideBounds`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride`.
Run `bash check.sh PATH` with **MaskPhase** and dependencies. This is an
additive packet. The earlier solver and its claims are unchanged.
No concrete mask search is performed.

## Bounds

For a proposed nonempty list l of length q, set L=2p equal to the
shortest **even multiple of q**: q for q even and 2q for q odd. No
assumption that q itself is primitive is made. Consider l repeated
through the L offsets 0,...,L−1. With any marked offset d in this range,
let a be the number of marked offsets of the same parity as d; let b
be the number on the other parity. Thus a>0. Define

    J = floor((p−a)/2)
    D = ceil(J/a)
    M = 2(p−a)D
    N = 2^M .

`witness` proves that if l occurs, there exists a finite normalized
seed among N read-transcript indices, with at most M initial black
entries, heading east at the origin. The seed has from time zero an
actual translating motion and repeating reads with period 2pk for
some 1≤k≤N, east displacement ka, and transverse magnitude kb.
The requested ordered mask starts at departure
**2pN+(2p−d−1)** in its tight historical enclosure, not asserted
to be its earliest start. Every positive component fee must satisfy
21a≤p and a≡p mod 2 (likewise for b when b>0).

`heaviest` chooses the larger of the two fees (even-offset lane wins
ties) and its first marked offset. `denser` proves this minimizes M
among the marked-offset choices. `smaller` proves strictly smaller
transcript, index and physical-period bounds than the earlier universal
mask-global bounds M₀=2q floor((q−1)/2), N₀=2^M₀ and 2qN₀ when q≥3 and a>0. For even q, `even_bound` also
gives M≤(q−2)floor((q−2)/4). This is not a reduction relative to the unknown minimal memory
actually needed by each mask; no such optimum or primitive period is claimed.

## Geometry and replay

* The stride is even, so the chosen marked parity lies on one axis.
  Rotate if needed. After p startup samples, the historical width is
  at least p. From an eastern sample at the running maximum there are
  at most p horizontal moves until the next post. The rear wall is
  therefore fixed during the stride; every crossing on that axis is
  eastern, not merely the distinguished phase (`locked`, `all_east`).
  The per-axis clock transfers the exact count a to this interval,
  giving an advance of exactly a columns (`charge`, `rails`).
* In p horizontal moves with net gain a there are at most J backward
  moves (`Rail.inside`). `gaps_iff` gives the exact ceiling for D:
  D≤n iff J≤na. After D strides, subsequent retreat never passes the
  original post. Moreover at the D-th post the ant is Da columns ahead,
  so even its preceding 2Da ticks are safe. This proves `Rail.guard`
  from tick **M** onward, rather than merely after 2pD ticks.
* N+1 names of length M give a collision. Initial translated agreement
  on the fresh eastern half-plane, matching reads for the first M ticks
  and the guard then force the physical period. The candidate construction
  uses the earlier first-read reconstruction and post-period mark
  saturation. The time adjustment `reset_time` preserves the literal
  ordered mask, not just its cyclic class.

## Executable decision

`decision_iff` proves the new Boolean equivalent to global occurrence
on some legitimate view at some start. `agrees` equates it to the
earlier Boolean. Empty/all-zero lists and impossible lane fees are
rejected before candidate search. `selected` certifies the index,
finite initial ink bound, legitimacy and requested clock at the stated
reset for a returned witness. The stronger immediate physical witness
is existential; it is not asserted of every index accepted by this
simpler search. The per-candidate fixed-onset detector is unchanged.
This does not decide eventual capture of a given arbitrary seed.

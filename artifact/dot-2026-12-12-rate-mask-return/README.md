# Global mask occurrence by direct finite returns

Entry point `import ReturnSearch`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check`.
Run `bash check.sh PATH` with **StrideBounds** and dependencies.
No concrete search is performed in this replay.

## What the executable decides

`decides_iff` proves `decides l = true ↔ Occurs l`: a nonempty literal
list l of q bits occurs indefinitely, in the stated phase, as the
record mask of some trajectory with legitimate finite enclosure from
some time on. `same_verdict` proves agreement with the previous weighted
solver. This is not a test for eventual capture on a prescribed board.

As before use L=2p, the shortest even multiple of q; over these L offsets
let a be the larger marked parity count, b the smaller, and d the first
marked offset in the larger class (even class wins ties). Let
D=ceil(floor((p−a)/2)/a), M=2(p−a)D and N=2^M. An unmarked list and
impossible parity counts are rejected before the enumeration.

`seek` returns an optional pair (r,k). For each transcript index
0≤r<N it takes only the **first** positive k≤N for which the length-M
read prefix repeats at P=Lk. It checks a finite physical return and
a post-return block of ordered record bits there, never invoking the
old fixed-onset detector. A failure discards this r.

`result` and `drift` certify **every returned pair**. Its seed has at
most M initial black entries, translates from state time zero with
period P, repeats its reads, and has displacement (ka,±kb), ka>0.
Its tight enclosure has the requested mask literally from departure
**P+(L−d−1)**. No earliest-onset assertion is made.

## Finite data used

* The names compare read colors at departures [0,M) and [P,P+M).
  Even on a miss, looking through k=N needs no read at or beyond
  LN+M. These are time horizons, not running-time or allocation bounds.
* On a hit, the physical test uses the exact black lists at state times
  0 and P to certify both eastern half-planes white from each head
  onward. It compares the headings and east advance and checks that
  the x positions at times M,...,M+P−1 are at least the initial x.
  Repeated reads up to M and this guard thereafter support pumping
  (`Pass.sound`).
* The record and mass tests use departures [P,2P), hence arrivals
  through **state time 2P inclusive**, with the same tight initial
  rectangle and the real prefix history. The mass must equal the
  displacement's L1 norm. This forces saturation, and the phase
  adjustment then gives the ordered mask (`Visible.sound`).
  Overall a hit uses states no later than max(2P,P+M); the read
  on the name side ends at P+M−1 when M>0.

## Why a first match is complete

The canonical trajectory obtained by cropping to a length-M transcript
is a translated copy of an actual source tail. The black subset property
persists under matching toggles, so the copy inherits a fresh eastern
half-plane, heading, exact gain and retreat guard at all posts. Every
positive name match therefore passes the physical test. Reflecting this
motion to the original source, whose mask is given, and comparing records
after saturation proves that every such match also passes the bit test.
`clean_index` gives at least one such index with a bounded positive
match, and `clean_success` proves it survives the first-match rule.
This does **not** require a claim about later matches at a discarded
index, nor an assumption that the proposed list has primitive length.

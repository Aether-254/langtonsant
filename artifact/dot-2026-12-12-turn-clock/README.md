# Reading directed edges and turns from endpoint boards

Run `bash check.sh` with Lean 4.36.0 in the release tree. The script
rebuilds the required project and sibling-artifact modules, checks this
packet with warnings as errors and compares the complete 64-entry axiom
audit. All statements below are in `LangtonsAnt.ReadClock`.

**Input.** The initial state, the final board and a duplicate-free
finite list covering their board differences suffice. The list may
include unchanged cells. There is no final head pose, elapsed time or
intermediate trajectory in these decoders' input. The correctness
theorems quantify over actual finite runs; they do not decide whether
a proposed board is reachable. No finite-support assumption is needed.

## Edges and cuts

* `directed_run` reads the number of traversals of the directed edge
  arriving at a chosen point with a chosen heading, modulo **4**.
  `any_traffic` allows arbitrary integer prices on all directed edges.
* `priced_run` reads a sum of cut crossings modulo **8**, with an
  arbitrary integer price per parallel axial cut. Cut i separates i−1
  from i, and both directions pay the same price.
* `traffic` bills the actual steps: arrivals at times 1 through n.
  `traffic_eq` adds the final arrival and removes the initial virtual
  one when converting a sum on the poses at times 0 through n−1.
* For a single compatible directed edge the admissible moduli divide 4
  (`sharp_directed`); for a single whole axial cut they divide 8
  (`sharp_actual_cut`). Both are equivalences, even allowing a common
  denominator in the laws defined below.

## Exact local classification

Fix the conserved class a = (x+y + [horizontal arrival]) mod 2.
An integer price G may depend on point q, incoming heading d and
the read bit b. Write s(b)=+1 for white (right turn) and −1 for
black (left turn). With (q',d') the next pose, an integer
`TurnLaw` requires, for **every** compatible pose and either bit,

    G(q,d,b) ≡ P(q',d') − P(q,d) + s(b) W(q)     mod m.

The signed flips telescope to the weighted bit difference. The prior
board-trace decoder recovers the final pose. This gives the endpoint
formula `turn_run`. The sharpness claims concern these additive
one-step laws, **not** arbitrary algorithms on snapshots.

At each q the two compatible headings give a four-entry table. Let
Δ(q) be the sum of the two white prices minus the sum of the two
black prices. Each unit square has one compatible directed lap: all
right turns when the upper-right arrival is east, all left turns
when it is north. Its signature is

    4 × (sum of the four lap prices) − s(lap bit) × (sum of corner Δ).

`turn_classification` gives two necessary and sufficient tests:
4w ≡ Δ(q) mod m must have an integer solution at every site, and m
must divide every square signature. For a price J depending only on
the incoming pose this reduces to m dividing four times each directed
lap sum (`pose_iff`).

For sufficiency, subtract the local flip share found by a four-way
residue test. The remaining table splits, modulo m, into an arrival
and a departure term. Move the departure term to the next arrival
with an endpoint correction. A stride-two primitive of differences
between opposite arrival prices then reduces the pose price to a
site price. The site-square criterion of the sibling read-clock
packet now applies. These constructions yield `readTurn_run`.

Allowing a common denominator means checking kG modulo km for some
positive integer k. Then the square test **alone** is necessary and
sufficient (`scaled_classification`); k=4 always suffices. The
executable `readScaled` reads this fourfold price and divides by four
(`readScaled_run`).

* The number of black reads admits modulus 2 with integer weights,
  but modulus 8 with a denominator (`black_plain`, `black_scaled`,
  `read_black`).
* Counting white reads with incoming heading north or east modulo 4
  forces the denominator to be a multiple of 4 (`four_required`).
* In class 1, the price charging just a white read with incoming east
  at (0,0) has a square of signature −1. Even a scaled parity law of
  this form fails (`no_parity`).

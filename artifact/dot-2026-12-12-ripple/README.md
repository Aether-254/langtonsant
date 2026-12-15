# One static bit of head position

`import RippleVerified`; all new names are in `LangtonsAnt.Ripple`.
At each integer position paint the bit

    σ(x,y) = (floor((x+1)/2) + floor(y/2)) mod 2.

Only the head coordinates enter this observation. No board value,
elapsed time, direction, or expanding bounding box enters the paint.
Let b(t) be the bit at the head just before step t.

## Exact identity on arbitrary boards

`decode` gives

    b(t) XOR b(t+2) = readColor(t+1) XOR key,

where key = (x₀+y₀+[initial heading horizontal]) mod 2. This is exactly
the existing conserved axis parity. `delta_period_iff` says a period P
of the two-step difference sequence from T is equivalent to a
translating pose period P from T+1. `period_iff` gives the stronger
raw-bit criterion: b has period P from T iff the pose translates from
T+1 by a vector (u,v) with u and v both even and u+v divisible by four.
Two consecutive marks distinguish the even case; the translated
heading at T+1 also locates the translated position at T.

If the read stream has a least positive eventual period P,
`least_iff` identifies the least positive eventual bit period as P
when the corresponding translation preserves the paint, and 2P
otherwise. This is a criterion, not an assertion that both cases
occur for finite initial boards.

## Finite support and what is recoverable

* `common_read`: any two ants on finite initial boards have an index
  with equal reads. Normalize both poses, and assume all observations
  of color differ. Then the trajectories stay mirrored. Paired flips
  preserve their initial disagreement set after reflection, so all
  queries of one ant would lie in a fixed finite union of supports.
  This contradicts escape. The finite-prefix version `confined` only
  confines queries through the stated prefix.
* `candidate`: for a bit tail actually emitted by a finite board,
  exactly one of the two constant-key decodings is a read stream of
  a finite board. This is a mathematical uniqueness statement, not
  a finite-time algorithm for selecting the key. `trace_key` and
  `trace_iff` compare traces starting at unrelated times.
* `standard_iff` and `standard_least_iff`: on any finite initial board,
  eventual standard behavior is equivalent to eventual periodicity
  of b with period 104, equivalently least positive eventual bit period
  104. This uses the certified read-period classification. It does
  not prove that every finite initial board has that property.
* `sharp`: two finite boards have identical head positions for all
  times, hence identical bit traces, and opposite initial reads.
  Both ultimately become standard. One bit trace is periodic from
  zero although its read sequence is only periodic from one, not
  zero. The first read is genuinely lost even with full positions.
* `negative_signal` and `negative_read`: reflecting about x = −1/2
  and interchanging all colors preserves the signal and complements
  every read. Hence requiring only one board to have finite support
  cannot suffice.

## Verification

The elementary stencil in `RippleBit` imports just `LangtonsAnt`.
The mirror proof uses `Symmetry`, the general translation criterion
uses `ReadTail`, and the standardness test imports
`Period104Verified`. Use Lean 4.36.0 with these direct dependencies
built and visible on `LEAN_PATH`, then run `bash check.sh --direct`.
This checks all hashes, builds the local modules in a new directory,
and audits the public proof axioms. There is no numerical sweep in
this packet.

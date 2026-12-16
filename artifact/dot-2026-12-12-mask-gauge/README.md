# Decoding the exact primitive record mask from an ordered read word

Entry point `import GaugeWheel`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge`.
Replay with `bash check.sh PATH` where PATH supplies **TurnPair** and its
dependencies. This packet is independent of the refutation chart.
No graph or period instance is searched.

## Geometry alone

Given a nonempty primitive read word w of length P, `profile w` starts
a geometric trace at the origin facing east. With a **one-point**
observation box it follows the turns w,w and returns the P box-expansion
bits at departure indices P,...,2P−1 in order. `extract w` takes the
primitive prefix of this list, without rotating it. Both functions are
executable. They do not check whether w is physically realizable.

The comparison box is not assumed to contain initial ink. For a true
motion suffix, resetting the measured box at the head can create extra
records, never remove a record (`inclusion`). When motion translates
every P ticks, the reset observation has at most the drift mass in
any P-block starting at n≥P. Once the original record signal is cycling
with any positive period, its corresponding block has exactly that
mass. Thus inclusion is equality (`exact_after`). In particular, when
both observations are periodic from their shared origin, the reset
geometry's second lap already determines the actual literal phase.
Rotation to an east-facing head at that origin is justified by
`compass`, which preserves the ordered bits and reads in all four cases.

* `decode`: simultaneous exact periodic reads w and nonempty mask l
  from U imply `atBit (profile w) = atBit l`, for an arbitrary historical
  rectangle. No finite-support premise is needed in this implication.
* `eventual_late`: even if the reads agree with w only sufficiently late
  relative to U, the records eventually agree with the profile **using
  the same U**. The actual rectangle may suppress records for an
  arbitrarily long initial interval. This is not a uniform onset bound
  at U+P or U+2P.
* `Realizable w` means a primitive w read periodically from some time by
  some finite-support initial state. `joint` proves

      Joint l w ↔ Realizable w ∧ extract w = shrink l.

  Thus the ordered read root identifies one ordered primitive mask,
  including when l itself is a repeated spelling. This is not uniqueness
  of a seed, enclosure, or heading.

## Exact phase and the whole necklace

For a realizable root, rotating w by i rotates both the full profile and
its primitive prefix by i. Given `Joint l w`, let q=|shrink l|.
`shifted` proves that rotating l by i and w by j gives another joint
observation **iff i ≡ j modulo q**, even allowing a new realization.
In particular a read rotation preserving the fixed literal mask must
be by a multiple of q.

`Necklace` asks only whether an accepted vertex (at any return length)
has a label that is any cyclic rotation of the given root. `aligned`
forces its original return length k and a shift divisible by q.
Therefore the phase families of TurnPair exhaust the **entire**
necklace at that mask: exactly one k-cycle for even q, exactly two
disjoint k-cycles for odd q. This does not identify distinct necklaces
of the same size.

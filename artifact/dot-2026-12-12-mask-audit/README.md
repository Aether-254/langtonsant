# Direct mask and read-word testing

Entry point `import AuditWitness`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Audit`.
Use `bash check.sh PATH` with **GaugeWheel** and its dependencies.
Symbolic only. The functions below do not enumerate compressed graphs,
read candidates or strip widths.

## What is checked?

For a proposed read spelling w of length P, `valid w` requires P>0
and applies the existing `checkConsistentWord P (atBit w)`. Its finite
conditions, from PeriodicWordCore, are:

* Start the turn trace at the origin facing north. The heading must
  return to north after P steps, with **nonzero** translation.
* At each i<P the read bit must equal the parity of the earlier visits
  to that site in the two-sided translating word. An earlier visit
  comes from phase j<i in the same block, or from a phase j<P in a
  strictly earlier translated block. The nonzero translation makes
  the positive shift unique for any such j.

`valid_iff` is exact for a periodic spelling on some finite-support
trajectory from a specified existential onset. It allows repetitions;
it does **not** check primitivity or a record mask. The independent
`prime` test requires P>0 and rootLen w = P.

## Literal phase

`test l w` requires prime and valid, then compares the primitive
geometric decoder output `Gauge.extract w` with `shrink l` for literal
equality. It is equivalent to `Joint l w`, to `LateJoint l w`, and to
the former roster lookup `recognizes l w`. No relative rotation of
one spelling is searched. When the pair passes, rotating both words
by i,j respectively passes exactly when i and j agree modulo the
primitive mask length (`rotations`).

`inferMask w` returns the unique primitive ordered mask for a realizable
primitive w and none otherwise. `checkPair l w` instead allows **both**
spellings to be nonprimitive and decodes the primitive prefix of w.
Empty inputs fail. Its semantics `Pair l w` still require a common
physical onset on a legitimate finite-ink observation.

## Witness

For any accepted pair with repetitions allowed, `witness` gives
`seedFor w`, the existing finite-support consistency realization: a
translation and the exact reads begin at time zero. Every fixed
historical observation rectangle eventually has record bits indexed by
the same zero phase of l. This is not necessarily exact at time zero.
For a successful primitive test, `minimal_seed` proves that P is the
least positive physical period even allowing later starts and that
the realization starts facing north. The north trace here and east
geometry in Gauge differ by a quarter-turn, which does not change the
untagged record signal or ordered reads.

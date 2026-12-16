# Moving reset periods and full metrics of read limits

Import `SignTraceLimit`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` supplying absolute compiled paths for
`SignTraceLocal`, `ActiveCompact`, `ChronicleModel` and their dependencies.
Seven local modules are rebuilt in a fresh directory and their axiom
audit compared. Verify with `sha256sum -c SHA256SUMS.txt`.
Published ActiveCompact.lean source SHA256:
`f36f1edd4e884b06098ece3996f9d0a36cecaba009a8086232a5a94a4c21ef0c`.

## Exact limit characterization

A physical state z is a read limit of s if each finite initial word of
z occurs at arbitrarily late starts in s (`Cluster`); `Along` additionally
requires the starts to lie in a specified set. The poses can differ.
For any cofinal set of starts, successive binary choices and the
published physical-word realization theorem give such a limit
(`extract`). Its ambient board may be infinite.

`Stable s P` means that for each fixed horizon n, every moving Hamming
window of lengths ≤n eventually agrees with its P-shift. The start may
depend on n. This is equivalent to **every actual read limit** having
the full P-periodic reset metric from time zero (`all`). Testing only
each limit's rows 0 and P also suffices (`row_only`), since shifts of
a read limit are read limits. One failed fixed gap yields an actual limit
with a failed comparison right at zero (`failed`). No restriction to
finite limits is used for the converse.

## Rotation and spectrum

With a positive stable period P, each limit has some witnessing
start-phase residue mod P. Every residue has at least one limit. Its
return pattern is exactly the persistent line pattern of s in that
phase (`Phase.hit`). All limit **metrics** are shifts by less than P of
one another (`orbit`); neither distinctness of these shifts nor equality
of their read streams or absolute poses is asserted. One fixed rotation
aligns any chosen limit with all sufficiently late moving windows of
each fixed horizon (`tracking`).

Hence every candidate period Q, also Q=0, is stable for s iff one
chosen limit has full metric Q-periodicity at zero (`spectrum`). For
a chosen limit with finite active ink this is also equivalent to some
physical Q-translation of that limit (`physical_spectrum`). The physical
start may be later than zero.

## Active patches

The published `Active.Compact.Patch` construction provides an actual
finite read limit by prefix continuity. In particular each such core
has full reset period P at zero and an eventual physical period P
(`core_metric`, `core_period`). For a nontranslating source with a
cofinally occurring finite active cap k, a core with fewer than k
initial marks suffices (`smaller`). These are statements about actual
limits, **not** arbitrary finite boards, and do not in themselves
transfer translation back to the source.

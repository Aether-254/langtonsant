# A duration-free checkerboard ledger for all diagonal drifts

Import `OddLedger` for both modules. No period cap, strip hypothesis,
primitivity assumption or numerical enumeration enters the proof.

## Word theorem (`LangtonsAnt.OddTransit`)

For a consistent word with zero layer drift, let W = max(x+y) − min(x+y).
Let B count its black reads at odd phases. Let M count odd-multiplicity
translation classes on the odd checkerboard, modulo the full drift.
The multiplicity here is the number of phase indices in one quotient
class, not the number of times a fixed physical cell was visited before P.

* `period_ledger`: **P = 4B + 2M**.
* `dark_floor`: **B ≥ W − 2**. Each interior odd layer must carry
  both directions of through traffic; both reads must be black.
* `wake_two`: **M ≥ 2** because both extreme layers are odd and each
  contains at least one singleton translation class.
* `wake_parity`: M and the first drift component have the same parity.
* `period_wake_width`: **P ≥ 4W − 8 + 2M**.
* `period_width_parity`: **P ≥ 4W − 4 + 2(k mod 2)**, where k is
  the absolute value of either drift component.
* `parity_tight_iff`: equality in this last estimate means precisely
  B = W − 2 and M = 2 + (k mod 2). This is not an existence claim.

## Physical equivalence (`LangtonsAnt.DiagonalFrame`)

`Exact s T v W` means the whole tail starting at T occupies an interval
of width W and reaches both endpoints. Its coordinate is x+y for
opposite drift signs and x−y for equal signs. Width counts gaps, not
rows. `Exact.first` puts both endpoint witnesses in [T, T+P), and
`Exact.minimal` and `Exact.unique` justify using the actual span.

For each k > 0, `exists_iff` is an equivalence at fixed P and W between
finite-support physical tails with absolute diagonal components k and
consistent words drifting (k,−k). The forward implication chooses
a heading phase, without assuming the heading at T. In reverse,
`realize` also supplies the exact periodic reads and north heading.

`LangtonsAnt.OddTransit.physical_width` gives the parity-adjusted bound
for this exact physical width. It applies only to translating tails,
not to arbitrary finite boards without such a hypothesis.

## Verification

From the repository root run `bash path/to/check.sh .`, or use
`--direct` with the imports already visible to Lean. The script
verifies SHA-256 digests, strictly rebuilds both files, and checks
the axioms of every public theorem against the standard allowlist.


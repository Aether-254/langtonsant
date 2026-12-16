# Decoding noisy historical record observations

Import `RibbonNoisyLimit`, namespace
`LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore`.
The physical criteria here explicitly take the `Plans` interface and
an `InkRectangle` containing the initial black cells. The input bits
indicate expansion of the historical enclosure at each **departure**,
not the color of the cell. Phase p means the comparison at index i
is one iff p+i is 0, 14, 47 or 57 modulo 104.

For a sample `w : Nat → Option Bool` starting at tick t, only
the stated initial segment of w is used. `none` is an erasure.
There may be at most e wrong nonerased bits compared with the actual
trajectory. Write u for the number of erasures. The error bound is
an external premise on the sample, not inferred by the algorithm.

## Two-way decision with a supplied positive record cycle

Supply a proof `SignalCycle ... U P` with P>0, and use t≥U. The cycle
need not be primitive. It cannot be inferred from a repeating sample.

* For 104 dividing P, let E be the **actual**, uncorrupted mismatch
  count on one P-block against phase p. Either E=0, or E is even
  and P≤260E (`dichotomy`). Repeating 3361 blocks, advancing both
  the time and the comparator, eliminates the finite intercept.
  An eventual exact match then pulls back to the initial block.
  Axis parity supplies evenness independently. Missing all marks on
  one axis is allowed.
* `recognize` tests clean data on exactly P ticks. `decode w P e`
  tolerates adversarial flips and erasures when
  **520(e+floor(u/2)) < P**. By `decode_none` it returns none
  precisely for the absence of any standard diagonal tail. By
  `decode_iff` and `decode_some` a result p<104 gives the unique
  phase matching all true record bits from t, not just the sample.
  With r = (206−(p mod 104)) mod 104, translation holds from
  t+r+2291, standard reads from t+r+2300. Here r<104 and p+r
  is 102 modulo 104.
* If 104 does not divide P, a standard tail is impossible. A single
  wrong bit costs two in the triangle inequality (when comparing
  the sample to two possible uncorrupted words); an erasure costs
  one. An odd last erasure is free because E is even. For instance
  P=104 allows one erasure and no wrong bits; P=624 allows one
  erasure and one wrong bit. No optimality is asserted.

## Positive detection without any cycle premise

`inspect w n e` accepts p only if **260(2e+u)+3361 ≤ n** and at most
e nonerased sample bits disagree with phase p. Given the actual
noise bound, `inspect_sound` finds r with
r+452≤260(2e+u)+3361 and p+r divisible by 104, exact continuation
at offsets i≥r, translation from t+r+417 and standard reads from
t+r+426. Successful panels agree after shifting their phases by
their start times (`inspect_phase`). A single rejection is **not**
a negative certificate.

On a true standard tail, every sufficiently late sample satisfying the
bounds returns its phase (`inspect_late`), even allowing independent
corruptions. With a fixed n,e and a sample meeting the bounds at
every t, `inspect_limit` gives eventual correctness; the cutoff is
existential, not an effective decision time for a negative answer.

Run `./check.sh` with absolute Lean search paths including
`RibbonSlope`, `RibbonSpectrumCommon`, `RecordAxisRates` and their
transitive dependencies. The seven modules are rebuilt and the axiom
reports compared. No numerical route proof is included in this packet.

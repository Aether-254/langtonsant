# Shorter simultaneous black-count predictors

Import `BucketPulse`, namespace `LangtonsAnt.Oblique.Clock.Bucket.Press`.
For a read prefix xs and an initial max-norm radius cap R centered at
the initial head, each procedure returns two half-open intervals. The
first contains exactly the counts N admitting a compatible initial
board satisfying the target, the second exactly those admitting a
compatible initial board failing it. These existential claims concern
the complete future, and the intervals can overlap.

* `single R T P xs` requires P>0 and at least T+P−1 observations.
  The target is a translation of lag P from time T.
* `family R T K xs` asks for some positive lag ≤K from T. Writing
  W=2⌊K/2⌋, the proved threshold is zero for K≤3, and otherwise
  T+max(W−1,2W−6). The procedure considers only positive even lags.
* For any shorter prefix the exact per-count procedures `judge`
  and `rangeJudge` explore extensions only up to those thresholds.

If the final bit of a candidate block is missing, the procedure
first tries false. A positive realization at **any** admissible count
excludes the true branch for **every** count by `Pulse.equal`.
For variable lag, `Pulse.Lock.bounded` supplies the corresponding
uniqueness. Its finite-support hypothesis is transferred via the
language of entire tapes having a finite positive witness. This is
equivalent to the original property on all tested finite boards.

The proof does not claim the variable-lag threshold is sharp or
that identical read tapes determine absolute headings or drifts.
Run `bash check.sh` for the manifest, Lean 4.36.0 replay, axiom
audit and example outputs.

# Boolean upper certificates from finite read words

`LangtonsAnt.Bilateral.Active.Trace.upper k q Q B M` is a Boolean
test. It rejects B=0. For B>0, each of the 2^(2B−1+M) bit words
produces one normalized finite board. The first encounter with a
position along the prescribed walk sets its initial color. The
test then runs the actual ant on that board. Inconsistent words
can produce redundant boards but cannot create false failures.

For each candidate let x,y count **all** visible hits in [0,B)
and [B,2B): at that snapshot there are at most k distinct currently
black sites queried in the next M positions including now. Require

    Q·y ≤ q·B   or   Q·(x+y) ≤ q·(2B).

`upper_iff` proves equivalence to the weak two-block condition
`Receipt.Paired (Billing.Probe k M) q Q B` on all sources, all
starts, and arbitrary sampled subsets of the two blocks, even for
infinite initial boards. At lag j<2B each M-position test fits
since j+M≤2B−1+M; the last one reaches this bound. The counting
lemmas also cover M=0 and empty samples.

Success gives uniform affine bounds for true future-active hits
and for visible hits, by ActiveReceipt. This does not certify
attainment or require a positive denominator. The test is proved
symbolically; there is no numerical run or feasible runtime claim.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveReceipt` and its dependencies. Both modules are rebuilt
and all 21 theorem axiom reports compared exactly.

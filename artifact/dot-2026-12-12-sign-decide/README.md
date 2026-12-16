# Exact decision for fixed-start affine Hamming steps

Import `SignTraceDecide` for the executable test, or
`SignCheckBlank` for the blank-orbit corollaries. Namespace
`LangtonsAnt.SignTrace.AffineCheck`. Use Lean 4.36.0 and run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`SignTraceAffine`, `ChordInspect`, `BlankHighway` and their
prerequisites. The script rebuilds the six local modules in a fresh
directory and compares the audit. Verify the package with
`sha256sum -c SHA256SUMS.txt`.

The exact positive-period verifier and ray tests are from
`artifact/dot-2026-12-12-chord-decision/ChordInspect.lean`,
SHA256 `cf742c557ec3bef81eb23ecb1931d18ce98f8206a12ade7e1f981fbec6d2f7b2`.
Use the published source, in particular `Oblique.Footprint.check_iff`
and `touches_iff`; the other chord-decision modules are unnecessary.

## Input and output

For a finite board f (arbitrary initial list, pose and direction) let
H(i) be its board's Hamming distance from **time zero**. Fix natural
numbers T and P. The question is

    H(i+P) − H(i) = d    for every i ≥ T,

where d is a signed integer. `test f T P d` decides that precise
statement (`test_iff`). `solve f T P` returns the unique `some d`
when the law holds and `none` otherwise (`solve_iff`, `rejected`).
This does not quantify over an unknown T or P. P=0 accepts exactly
d=0. For P>0 the guards reject odd P and any d outside [8,P].
Those are necessary conditions, not the full criterion.

## Why it terminates and is complete

1. `inspect` computes the P-step signed balance at T using the
   original black list. It then advances two finite ant states in
   lockstep, comparing query disagreements for T≤i<U at i and i+P.
   This tests the affine equations at **T≤i≤U**, including the
   boundary equation at U; the snapshots extend through U+P.
   It need not construct the changing Hamming sets.
2. `geometry` computes the only possible drift from the positions
   at U and U+P. The exact `Footprint.check` at U tests translation.
   On success `clear` checks the P phase rays against the initially
   black sites. `touches_exact` proves that for a genuine translating
   suffix these forward rays include **all and only** sites queried
   at i≥U. Thus the geometric check is necessary and sufficient
   for translation together with avoidance of the initial marks.
3. `verify f T U P d` combines these conditions and requires T≤U.
   Success suffices at **any** such proposed U for P>0. Failure is
   not generally conclusive there. At `U=cut f T P`, the earlier
   periodic disagreement deadline makes this check **complete**.
   No assumption that an arbitrary translating suffix admits a
   stronger half-plane restart guard is used.
4. `testAt f T P d trial` may try any convenient trial checkpoint
   first. On a failed trial it falls back to the complete bound.
   `test` uses trial=T. The tests are finite but may be expensive:
   the square bound uses the initial black extent relative to the
   head at T and can grow cubically in P. No runtime guarantee.

## Certified blank-orbit family

Without reducing the function on large numerical inputs,
`blank_result` proves for every T≥12080:

    solve finiteBlank T P = some (12·(P/104))  if 104 divides P,
                            none               otherwise.

This includes zero lag. The positive branch uses the previously
certified standard word and its signed growth, not an empirical
check. `blank_no` excludes all nonmultiples even at earlier T;
the statement does not claim 12080 is the earliest valid start.

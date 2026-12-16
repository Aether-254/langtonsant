# Forced alignment for a prescribed scalar Hamming step

Import `SignTraceAffine`, namespace
`LangtonsAnt.SignTrace.AffineCheck`. Use Lean 4.36.0 and run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`SignTraceWall`, `SignTraceHighway`, `FiniteAnt` and their
prerequisites. Both modules rebuild in a fresh directory and the
audit is compared. Verify with `sha256sum -c SHA256SUMS.txt`.

Let f be a finite initial board, H(i) its Hamming distance from
time zero, and d an integer. For fixed T,P ask whether **every**
i≥T satisfies H(i+P)−H(i)=d. At P=0 this is equivalent to d=0.
For P>0 it implies 8≤d≤P; d is a signed change, not a discovery
count. No uniqueness of the input black list is required.

The computable bound `cut f T P` is T if the list is empty.
Otherwise r is the maximum coordinate distance from the **head at
time T** to the initial black sites, and

    U = T + C(P)·(2r+1+P)²,
    C(P) = P/2 for P divisible by 4, P otherwise.

For P>0, `exact_cut` proves that the affine law holds iff all
three requirements below hold with U equal to this bound:

1. H(i+P)−H(i)=d for **T≤i≤U**, including the equation at U.
   This involves snapshots through U+P.
2. At every i≥U the head avoids all initially black sites.
3. A physical pose translation of period P holds from U.

Necessity comes from the periodic disagreement deadline, not a
restart assumption. Conversely these requirements are sufficient
for **any** U≥T: actual reads equal time-zero disagreement bits
on that suffix, so a single constant step applies there. The
equation at U fixes that constant to d. `net` gives its exact
signed read balance over [U,U+P).

This packet reduces the problem to a finite-prefix condition and
two geometric suffix conditions. It does not by itself implement
a finite ray test for the latter two, or decide whether some
unspecified future affine step exists.

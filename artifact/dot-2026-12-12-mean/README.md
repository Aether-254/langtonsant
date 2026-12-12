# Mean-length fresh cuts: a sub-doubling bit bound for drift

Let a finite-support trajectory eventually satisfy
B ≤ x+y ≤ B+W. Put q=⌊W/2⌋. Use the motif envelope from the sibling
artifact, E(0..4)=1,3,6,10,19 and E(k+5)=3E(k+3)+2E(k)+1. Define

    R = 4 ∑_{j<q} E(j) − 2             (natural subtraction)
    H = ∑_{j<q} (q−j) E(j).

`LangtonsAnt.DiagonalStrip.Mean.effective_bounds` proves there is a
translating, read-periodic tail of some positive period P and nonzero
drift (z,−z) with

    |z| ≤ 2^H,     P ≤ R |z|,     P ≤ R · 2^H.

The rate bound holds for *every* such displayed drift and period, not
only the selected witness. The drift bound is existential: it cannot
hold for arbitrary multiples of a given period. The two-sided estimates

    25 H + 132 ≤ 132 (11/6)^q,
     5 R +  48 ≤  48 (11/6)^q

are kernel-checked in integer form. The last bit inequality can be very
large. These are upper bounds, not feasible execution times or claims
of classification. Specialized low-width arguments may be sharper.

| W (also W+1) | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| H, drift bits | 74 | 146 | 282 | 530 | 991 | 1827 | 3369 | 6165 |
| R, rate | 154 | 286 | 542 | 990 | 1842 | 3342 | 6166 | 11182 |

## Why average length suffices

1. Choose the escape direction and a **minimal positive** drift m.
   Shift to a north-facing phase, translate the ant to the origin and
   work at the actual even span 2q′≤W. The resulting tail is periodic
   from time zero. A shorter drift found in this frame would also be
   one in the original orientation after shifting the start time.
2. Take m consecutive fresh east cuts. Record the actual east crossing
   times used by the finite half-plane replays. No two times in the
   concatenation have equal residues modulo P: repeating a phase moves
   its horizontal coordinate by an integer multiple of m, and these m
   cut locations have diameter m−1.
3. For an east departure its bottom-relative depth j is odd. The smaller
   reflected index r=min(j,2q′−1−j) therefore determines j. Encode this
   height by q′−1−r one bits and one terminating zero, with length q′−r.
   The motif bound, applied from the nearer wall, charges all occurrences
   of that height over **all m cuts together** by at most m E(r).
   There is no assumption of an E(r) quota at each individual cell.
4. The codewords for distinct cuts are prefix-free. Arbitrary binary
   padding still decodes to the original height trace with a suffix.
   Comparable replays on identical fresh half-planes would then agree,
   creating a strictly smaller positive drift.
5. `mean_code` is an integral prefix-code lemma: m distinct prefix-free
   codewords of total length ≤mH imply m≤2^H. Its proof splits on the
   first bit and uses the affine bound m(H+1)≤2^H+total length. This
   avoids analytic entropy inequalities and any enumeration of 2^H words.

`MeanSearch` transports the result to either diagonal direction and
the record-prefix checker. `bounded_twelve` is the equivalence with its
cutoff 286 · 2^146, **not** an evaluation of that search.

## Reproduce

With Lean 4.36.0 run `bash artifact/dot-2026-12-12-mean/check.sh`.
This rebuilds only the required project targets and checks all sibling
dependencies and the ten files here in a clean temporary directory.
The 21 public axiom reports are compared with `axioms.txt`. No native
reduction, unproved assumption or external certificate is used. To check
the manifest, run `sha256sum -c SHA256SUMS.txt` in this directory.

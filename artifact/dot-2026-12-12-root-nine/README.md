# Exact high-frequency prefix profile and optimal affine intercepts

Namespace `LangtonsAnt.RangePower.Root`; the main entry point is
`RootNine.lean`. Write V(n) for the number of queries of a chosen site
during a length-n window. The terminal pose is not counted. The board,
starting time, site and heading are arbitrary.

## Uniform bounds

`nine_windows` gives **100 V(n) ≤ 11 n + 305**. The additive constant
is optimal for this slope, even on finite boards. Thus the uniform
upper asymptotic frequency is at most 11/100, strictly below 1/9.
The asymptotic slope is **not** claimed optimal.

More generally fix natural a,b,K with 11a ≤ 100b. The bound

    a V(n) ≤ b n + K

holds for every window iff

    K ≥ max(0, a−b, 4a−13b, 8a−45b).

This is `affine_iff`, and `affine_finite_iff` gives the same answer with
finite-support boards only. In particular 9 V(n) ≤ n+27 and 8 V(n) ≤ n+19
are sharp at their respective slopes. Interpolation uses the attained
corners (n,V) = (1,1), (13,4), (45,8). Four consecutive sites are
distinct. The previous 42/5 line then implies the slope-8 estimate
except for a supposed five hits in 20 queries; that would require the
same site at both ends of an odd-length path.

## All prefix thresholds above 11/100

Natural c,L satisfy **11L < 100c**. Consider the simultaneous inequalities
c k ≤ L V(k) for **every** 0 ≤ k ≤ n, not a test solely at time n.
For L > 0, read the first applicable row:

| condition on c/L | quota |
| --- | ---: |
| ≤ 1/9 | 15 |
| ≤ 3/26 | 13 |
| ≤ 9/76 | 12 |
| ≤ 1/8 | 10 |
| ≤ 2/15 | 9 |
| ≤ 7/48 | 8 |
| ≤ 5/32 | 7 |
| ≤ 1/5 | 5 |
| ≤ 1/4 | 4 |
| otherwise | 1 |

The exact largest possible n is **floor(L · quota / c)**. The Lean
definition uses cross products, including the L=0 case with horizon
zero. `profile_exact`, `profile_finite` and `profile_test` characterize
attainability by arbitrary boards, by canonical finite boards, and by
the executable rooted test. The quota caps the number of hits on such
a prefix and is itself attained at the last possible n when c ≤ L.

At 1/9 a finite board survives all prefixes through **135**. No board
survives through **136**. At the excluded endpoint 11/100 the different,
**strict** test 11 k < 100 V(k) for every positive k ≤ n is attainable
exactly through **136**. No equality-case deadline for the weak 11/100
test is asserted.

## Verification

The upper scan uses the online paired-coordinate tape from RootEight.
Translation, rotation and optional reflection with complementation reduce
the check to a white origin facing north. Complementation need not
preserve finite support; the upper argument allows arbitrary boards.
At elapsed time T with V visits, update the running maximum q of
floor(630 T / V), using zero for division by zero. A passing rational
threshold requires c q ≤ 630 L. The checked profile verifies minimum
grades for each hit count, a maximum of 15 hits, and the affine line
on surviving paths. Alternating-axis distance prunes a branch only when
no further hit can maintain strict credit. A finite strict path can be
lifted to a weak test of slightly larger rational frequency. Cutting
off nonpositive-credit prefixes extends the line to arbitrary windows.

The mirrored scan has 383,237 nodes: 189 kernel reductions and 370
verified joins. Every child argument is checked, including the known-bit
case. The splitter is not trusted; `Profile.checked` depends only on
propext. Independent finite black sets realize the grades by actual
ant playback. The lower argument needs no search-completeness claim.

## Replay

Use Python 3, Lean 4.36.0 and compiled `RootEight` and its dependencies.
Run `sha256sum -c SHA256SUMS.txt`, then `bash check.sh "$PREREQUISITE_PATH"`.
The script regenerates and compares the partitioned proof, rebuilds
19 modules with warnings fatal, and compares all 86 public theorem
axiom reports. The seven numerical batches are independent; each
has its own module boundary.

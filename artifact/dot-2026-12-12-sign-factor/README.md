# Changing a fixed observation reference on finite factors

Import `SignTraceFactors`, namespace `LangtonsAnt.SignTrace`.
Use `bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and absolute
paths for compiled `SignTraceTransfer` and its prerequisites.
The script rebuilds all seven modules in a fresh directory and
compares the audit. Verify with `sha256sum -c SHA256SUMS.txt`.

This concerns **streams** and needs no finite-support assumption
on the initial board or on either of the two reference colorings.
Let f_R(i)=read(i) XOR R(pos_i), the disagreement at the query.
Fix R,Q and a finite list X of K sites, with Q=R XOR c outside X
for a fixed background complement c. The public inputs are R,Q,
X,c and the length n, plus the common axis class when used below.

## Executable bidirectional conversion

A factor starts at a and contains n bits from [a,a+n). The
auxiliary hint is either **no contact** or the index j<n and
absolute pose of the first query of X. The heading reported is
the heading **before** the turn at j. `first` verifies the hint.

* Before first contact, XOR with c. If there is no contact this
  gives the full word (`absent`), including a zero-length factor.
* At first contact, use the supplied pose and f_R(j) to recover
  the current read by XOR with R at that position. This yields the
  Q bit and the next pose, so iterate to the end. The argument is
  independent of later revisits or reference exceptions.
* `translated`, `back`, `exact` and `ambiguity` check the forward,
  reverse and pointwise answers. The **same** ordinal suffices in
  either direction, not one fresh hint per letter. It does not
  require knowing the physical board or the window start a.
  The encoder does use the actual window poses.

The general pool has 4nK+1 entries (`any_window`). With a common
known **axisParity at the window start**, the pool has 2nK+1 entries
(`fixed_axis`). This invariant is (x+y+horizontal-heading-bit) mod 2,
not just the heading axis. At a proposed contact site it determines
the heading axis there and leaves two possible signs. The invariant
is constant on any one orbit (`same_orbit`). If K=0 or n=0 both
pools have just the no-contact symbol. These are sufficient counts,
not optimality claims.

## Actual distinct-factor counts

For any common family F of (state, start) pairs, p_R(n) counts
distinct f_R words. The mathematical dictionary filters the list
of all binary words by occurrence; the executable transducer does
not decide occurrence in an infinite family. `general` proves

    p_Q(n) ≤ (4nK+1) p_R(n),    p_R(n) ≤ (4nK+1) p_Q(n).

The factor is 2nK+1 for a common axis class or one orbit
(`oriented_ratio`, `single`). At K=0 counts are equal. For a
fixed finite-support initial board, take R equal to that board and
Q uniformly white to compare the time-zero Hamming down-step
indicator and the read-color word (`supported`). General references
need not define finite Hamming totals.

`symmetric` proves that whenever n≥(4Kk+5)k, the k-th power
of each factor count is bounded by 2^n times the other k-th power.
In particular `zero_entropy` preserves the integer condition
“for every k, p(n)^k≤2^n for all sufficiently large n.” It does
not assert that condition holds for every orbit.

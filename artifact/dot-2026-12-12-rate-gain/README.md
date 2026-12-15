# Beating the all-zero Hamming baseline

Import `RibbonGain`. Run `./check.sh "$SEARCH_PATH"` with absolute
paths containing `RibbonErrors`, `RecordRigidity` and their transitive
imports. This builds nine modules in a fresh directory and checks
the Lean 4.36.0 axiom reports. Namespace:
`LangtonsAnt.FinitePassage.Span.Ribbon.Gain`.

There is **no** Plans, Routes or further numerical table assumption.

## Comparison and quantifiers

At departure t+i the actual bit is whether the arrival enlarges any
edge of the historical enclosure. At phase p+i the target `pulse` is
one at residues 0, 14, 47, 57 modulo 104. On i=0,...,n−1 let

* M = `marks p n`: number of target ones, exactly the Hamming loss
  of an all-zero word.
* E = `Ribbon.errors s a b c d t p n`: the actual Hamming loss.

`Uniform` requires one fixed K>0 such that, at arbitrarily large n,
there exist t,p with n+K·E≤K·M. Starts and comparison phases may vary.
`uniform_iff` shows this is equivalent to `Below`: there is a fixed
K>0 and arbitrarily long windows with E/n ≤ (1−1/K)/26. The two
reciprocals may differ. A merely positive gain M−E with vanishing
rate does **not** meet the stated hypothesis.

With the initial ink enclosed, `Uniform.physical` and `Below.physical`
give a translating tail and divisibility by 104 of **every** physical
period, regardless of onset or drift. `Uniform.signal` separately
requires every eventual period of this record signal to be divisible
by 104, without an ink assumption. In particular these conclusions
do not assert least period 104 or the standard read word.

## Finite certificate

For L>0 with 4K≤recordCharge(L), one interval satisfying

    8 K L < n,      n + K E ≤ K M

suffices for `finite_margin` under the same ink premise. The more
general `finite` accepts D·E+n+4·D·L<D·M with 2D≤recordCharge(L).
The conclusion `Found s t n L` supplies a genuine translating pose
from u, with t≤u, 0<P≤L, u+P≤t+n, 104 dividing P, and exact read
agreement at lag P from u. Every physical period of the trajectory
is 104-divisible. The scale L may be enormous.

Before the first L-block with a local translating witness, use the
local event bound on each whole block. If an unrelated nonmultiple
period exists, `pull` and `reduce` bring one back to that block and
reduce it to length at most L. After the block each actual record
persists at every multiple of this period. For P not divisible by
104, either P or 3P shifts **every** target mark to a target zero.
This proves `orbit_gcd` (at most half target hits on every proper
phase orbit), and charges each true positive to a distinct false
positive. The last at most 3L images can fall beyond the right
endpoint; `charge` explicitly budgets them. Together with the first
witness block (or the short unfinished suffix) this costs at most 4L.

## On an already periodic signal

Given `SignalCycle s a b c d U P` and P>0, `test_any` shows that
`Below` holds iff `score` succeeds on the synchronized P·104 block
starting at U. If 104 divides P, `test` uses P ticks directly. The
test checks all 104 phases for strict improvement on a **whole**
synchronized block. It does not infer a cycle from repeated samples.

# Sparse parity observations recover the whole query partition

Import `SignTraceSlice`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Quota.Slice`. Run
`bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and absolute compiled
paths to `SignTraceYield` and all transitive inputs. Verify with
`sha256sum -c SHA256SUMS.txt`. No new numeric replay.

Write R(a,m)=`Quota.size s a m`, the number of distinct sites queried
on [a,a+m). `film s a k` is one bit, the oddness of R(a,4k+1).
Only k>0 is needed: lengths 5,9,13,… . No selected sites, shape,
heading, initial support, raw read bits or absolute coordinates are
needed by the decoder once the parity observations are given.

### Finite equivalence, with endpoints

For two paths with starting times T,U and a box of L consecutive
queries, the following are equivalent for every length cap n:

* Matching bits at every relative offset a and k>0 with 4k+1≤n
  and a+(4k+1)≤L.
* Equal R on every contained window of length at most n.
* The same consecutive-visit relation, or equivalently the same
  site coincidence relation, for all pairs a,a+d with a+d<L, d<n.

See `box`, `parity`, `finite`, `finite_next`. In particular n=L
recovers the entire query partition, not absolute positions. Empty
and singleton counts are always 0 and 1, so n=0 or n=1 needs no bits.
The last counted query is at relative index L−1 when L>0.

For m≥0 the symmetric natural-number identity `mixed` is

    R(a,m+1) + R(a+1,m+1)
      = R(a,m+2) + R(a+1,m) + [Next(a,a+m+1)].

The largest interval includes the later visit a+m+1. `Next` means
equal sites without a visit to that site strictly between them; m=0
is allowed. A nonzero correction requires 4 dividing m+1 by the site
clock. Thus unless m+2 is 1 mod 4 the new 0/1 increment equals the
shorter shifted increment. At the remaining lengths the observed
parity and previous count determine the exact count. `decode` is an
executable recursion with no subtraction; `reconstruct` proves its
answer for all n and `event_iff` verifies the consecutive-pair test.
No efficiency or minimality is claimed.

### Distinct global quantifiers

* Fixed-horizon reset stability for P iff **each** positive k has a
  possibly different cutoff after which its parity column repeats
  with shift P (`matches_iff`). This is also equivalent to the same
  per-length test on all exact counts (`sizes`).
* One common cutoff for all k gives a whole reset period; under finite
  active supply it is equivalent to a physical P-translation
  (`one_cutoff`). The physical onset need not equal the cutoff.
* With separate cutoffs, P>0 and finite active supply, the extra
  comparison `Catches` forces at least one finite-active read limit.
  At fixed start a, for every d>0 there must be arbitrarily large n
  for which arbitrarily late length-n windows exceed R(a,n) by at
  most n/d. The comparison uses the bit decoder exclusively.

For P=104, using the separately verified finite-limit bridge,
`Matches` and `Catches` together characterize eventual standardness.
The bridge stays explicit here to avoid importing the large classifier:

```lean
import SignTraceCap
import SignTraceSlice
namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
open Bilateral.Active
example {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Matches (film s) 104 ∧ Catches (film s) 0 :=
  standard (Supply.of_finite hf)
    (fun h hz => Limit.Capped.supplied_criterion.mpr ⟨h,hz⟩) 0
end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
```

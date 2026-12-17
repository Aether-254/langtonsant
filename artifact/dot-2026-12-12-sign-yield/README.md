# Distinct-site growth of the source, limits, and late windows

Import `SignTraceYield`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`SignTraceQuota` and its transitive inputs. Verify with
`sha256sum -c SHA256SUMS.txt`. No new numeric replay.

Write R(s,a,n)=`Quota.size s a n` for the number of distinct sites in the
n queries [a,a+n), with novelty reset at a. The global prefix is a=0.
All results below use P>0 and `Stable s P` (a separate cutoff for
each horizon) unless a whole period is assumed instead.

### Exact local profile

`shape` gives a width W and a template F(t,n)=`pattern s P t n` read
from the persistent lines. With Q(t,n) the source-flag quota and k the
number of flags per period:

* Q ≤ F ≤ Q+W. For n≥W, F(t,n)=Q(t,n)+fee(t), with fee(t) in [0,W]
  determined by t mod P. Hence F(t,n+P)−F(t,n)=k and F(t,mP)=mk+fee(t)
  once the shorter length reaches W.
* Every actual read limit z has a phase r such that **all** b,n satisfy
  R(z,b,n)=F(r+b,n). No finite support of the limit is needed.
* For each fixed n, R(s,b,n)=F(b,n) for every sufficiently late b.
  The cutoff depends on n. This is not a uniform growing-window law.

### The linear deficit

Suppose the source has finite active supply and **every** read limit
has infinite active supply. Then there is one D>0 such that for every
fixed source start a some constant C works for all of the following:

* D R(s,a,n)+n ≤ D Q(a,n)+C for every n (`lost`).
* D R(s,a,n)+n ≤ D R(z,b,n)+C for every actual limit z and all b,n.
* D R(s,a,n)+n ≤ D R(s,b,n)+C for each n and all sufficiently late b
  depending on n (last two: `deficit`).

One can enlarge C to use the same value throughout; the unaligned
comparison adds D(P−1). Thus the source's global distinct-site growth
loses at least 1/D in upper slope against k/P. `cost` uses the open
interval (t,t+D+1) from `FrequentOld`, charging one missed source flag
in each disjoint D-block after a single initial discard. The ledger's
left-edge allowance T+W is also paid only once. This is neither an
assertion about black-site population nor a repeated charge per block.

### Comparison criteria

A whole reset period gives bounded differences in the required
direction (`bounded`). Conversely, given finite active source supply
and Stable P, any one of the following forces **some finite-active read
limit** (`finite_limit`): for every d>0 and arbitrarily large n, the
source prefix relative to fixed a is within n/d from below of

1. arbitrarily late windows of the same length (`Follows`), or
2. the quota, restricting n to multiples of P (`AtSlope`), or
3. one fixed read limit and starting offset (`Tracks`).

No arbitrary-P transfer of a limit's translation to the source is
inferred. For P=104 each comparison together with Stable 104 is
equivalent to eventual standardness given the separately checked
finite-limit bridge. This packet keeps that bridge explicit and
does not reimport the large classifier. The application is:

```lean
import SignTraceCap
import SignTraceYield
namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
open Bilateral.Active
example {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Stable s 104 ∧ Follows s 0 :=
  standard_follows (Supply.of_finite hf)
    (fun h hz => Limit.Capped.supplied_criterion.mpr ⟨h,hz⟩) 0
end LangtonsAnt.SignTrace.Grid.Local.Quota.Profiles
```

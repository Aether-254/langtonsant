# Executable distinct-site reader from even-length parity only

Import `SignTraceReader`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader`.
Run `bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and absolute compiled
paths for `SignTraceRunway` and all transitive inputs. Verify with
`sha256sum -c SHA256SUMS.txt`. The proof is symbolic, with no scans.

### Input and output

`reel s a k` is the parity of the distinct-site count in queries
[a,a+4k+2). Only positive k is observed. `localSize F a n` takes a
Boolean film and two indices, not an ant state, raw reads or positions.
For an actual film its answer is exactly the distinct-site count on
[a,a+n), including the cases n=0,1 (`localSize_eq`).

With k=floor((n−1)/4) (natural subtraction), need(n) is 0 for k=0,
15 for k=1, and 8k+3 thereafter. The reader restarts at a and uses
only the columns 1≤j≤k on windows contained wholly in
[a,a+max(n,need(n))). `clip` replaces the other entries by false.
More generally if L≥need(n), `locality` says that **arbitrary** films
agreeing on those columns inside an L-query box give equal decoded
counts on all contained windows of lengths ≤n. Correct interpretation
as distinct-site counts is required only for actual ant films.

### Decoding

At a critical length m+2≡1 mod 4, let J(i) denote the consecutive
return at lag m+1. The parity of R(i,m+3) is observed. XOR it with
the parity of the sum of R at lengths m+1 on offsets i,i+1,i+2
and m on offsets i+1,i+2. The result is exactly the change from J(i)
to J(i+1), by `equation` and `changes`.

Try initial true and propagate this signal. The local `test` checks
only the proved distance-two exclusion and the aligned-run exclusion
through offset 4 max(2,floor((m+1)/4))+2 inclusive. The actual string
passes, and two complementary strings cannot both pass. Thus the test
result supplies the actual initial bit, and the same recurrence gives
the full row. A return means zero size increment. Without a return
one copies the shorter shifted window's 0/1 increment. No subtraction
or test for arbitrary film realizability is needed.

This is a specification by executable recursion. It can recompute
subproblems; no time or space complexity is claimed.

### Period criterion

`standard` combines the per-column shift test and the decoded growth
comparison **both on the even reel**. Each column can have a distinct
cutoff. At fixed a, for every d>0 there must be arbitrarily large n
for which there are arbitrarily late length-n windows whose counts
are at most R(a,n)+n/d. This is not a finite-time decision rule.
The 104 bridge is explicit to avoid a large classifier import:

```lean
import SignTraceCap
import SignTraceReader
namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
open Bilateral.Active
example {s : State} (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ Matches (reel s) 104 ∧ KeepsUp (reel s) 0 :=
  standard (Supply.of_finite hf)
    (fun h hz => Limit.Capped.supplied_criterion.mpr ⟨h,hz⟩) 0
end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
```

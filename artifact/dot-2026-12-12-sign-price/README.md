# Primal and dual certificates for time-ordered route length

Import `SignTracePrice`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Price`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTraceRoute` and its dependencies. Eight modules
are rebuilt and all printed dependencies compared. Verify with
`sha256sum -c SHA256SUMS.txt`.

## Exact duality

Fix T≤b≤t. A route may start at any query p in [T,b], then keep
strictly increasing directed edge indices from [p,t) with all omitted
subpaths joining at identical sites. There are no reverse edges.
An admissible dual price is a natural number u(i) per time, subject to:

1. u(i)=0 throughout [T,b].
2. u(i+1)≤u(i)+1 on moves T≤i<t.
3. u(j)≤u(i) whenever T≤i≤j≤t and the two query sites agree.

No constraint outside [T,t], no prior visits before T. Condition 3
can use only consecutive visits to a site (`local_iff`); it does not
impose monotonicity between arbitrary successive times.

`duality` proves **minimum retained edge count = maximum terminal price**.
Both are attained. In fact one label sequence simultaneously maximizes
each u(i) on the entire interval. Every label gives a valid lower bound
even if t=b or T=b=t, when the answer is zero. More generally the cost
vanishes iff the terminal site occurred in [T,b] (`empty_iff`).
Expanding the free-start interval cannot raise the minimum (`wider`).

## Causal optimizer

`ticket s T b i` returns the selected start and a reversed list of kept
indices; use `.kept` for forward order. `bill` is its length. The desk at
index i has processed only queries strictly before i. Each query installs
the cheaper of a new proposal and the site's saved ticket; ties prefer
the proposal. Through b the proposal is the empty route starting right
there. Subsequently it appends edge i−1 to the optimizer for i−1.
This yields the exact recurrence: on first visit since T, previous
time's bill +1; on revisit, the minimum of that and the previous
visit's bill (`new_bill`, `next_bill`). The route itself, not only
the numeric bill, is certified by `route`. No runtime bound is claimed.

`Pattern.ticket_eq` transports the chosen ticket under an absolute time
shift, using only the pairwise equality pattern of sites in the finite
observed interval. No coordinates, headings or earlier/later positions
are needed for the comparison. `horizon` proves the reset Hamming strip
test through n moves (at all offsets) is equivalent to transport of
all these tickets with terminal gaps **strictly below n**; conversely
only the zero flags with T=b are needed. `stable` keeps the per-horizon
cutoffs separate. This is not a common all-horizon claim.

`burst_price` and `burst_dual` characterize the earlier Route.Burst
obstruction by the causal minimum bill, or by the existence of dual
certificates which may vary with the interval. `low` bounds every such
price under finite active source supply, positive stable period and
infinite active supply in every actual read limit. No unconditional
dynamical behavior is inferred from the finite algorithm.

# Adaptive site lists, pre-query misses and paid insertions

Entry point `import LedgerBook`, namespace
`LangtonsAnt.RangePower.Root.TraceBook.Ledger`. Use Lean 4.36.0
with compiled `TraceBook`, `BandEscape` and their prerequisites
on an absolute colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

## Accounting convention

Start with an arbitrary state s, possibly of infinite support.
In a half-open window of n queries, let pᵢ be the queried position
at time i. A plan is any sequence of lists Aᵢ, **even chosen with
knowledge of the future**. Each list at i<n has length at most m;
repeated entries are permitted. The list A₀ is arbitrary and free.

1. Test pᵢ against Aᵢ **before** allowing any insertion for this
   query. Count one miss if it is absent, regardless of the
   color read. Write F for the total (`failures`).
2. If i+1<n, keeping entries, evicting them and adding pᵢ are
   free. Count one paid insertion per **distinct** point of
   Aᵢ₊₁ outside Aᵢ ∪ {pᵢ}. Write P for their total
   (`importsPaid`). A later reimport can be charged again.
3. There is no charge for a transition after the last query.
   Lists from index n on are irrelevant; at n=0 both counts vanish.

Under `Demand`, Aᵢ₊₁ is a subset of Aᵢ ∪ {pᵢ} whenever
i+1<n. This is equivalent to P=0 (`free_iff`). Evictions and
bypassing a miss are still allowed. There is no claim for moving
lists with arbitrary **free** prefetches.

## Affine intercepts and all capacities

Let U(m)=cap(m) and use width and gain from `TraceBook`.
For m≤18 and natural q,a,K with q·width(m)≤a·gain(m),
`prefetch_iff` and `demand_iff` give the following common
minimum K for (a) qn≤a(F+P)+K over all plans, and
(b) qn≤aF+K over demand-only plans:

* qU(m) for m not in {3,5,7,9};
* max(qU(m),qU(m+1)−a) at those four odd capacities.

The same constants are necessary already for stationary lists
on canonical finite boards with ≤7 black cells (`needed`,
`finite_iff`). For instance at capacity 11 the demand rule
forces 7n≤48F+189; at capacity 18 arbitrary replacement forces
n≤56(F+P)+55. These are exact offsets at the stated slopes,
**not** optimal long-run rates.

For every capacity m, including arbitrarily large ones, let
H be the support horizon from `BandEscape`. Each g≥0 gives

    floor(n/(H(m+g)+1)) · (g+1) ≤ F+P

(`all_fees`). In particular demand-only plans at capacity 20
have F≥floor(n/1813). These all-capacity bounds are not sharp.

## Color and proof details

Each site queried in a block must occur in its initial list or
in a charge. Splitting the ledger preserves F and can only lose
a prefetch charge at the split. Thus the short-trace block proof
extends to moving plans with the very same constants. Necessity
uses the old stationary examples.

For color b, count b entries of A₀ plus charges whose site has
color b at the time of the charge, before that time's query.
This budget covers the initially b-colored queried sites: until
first use their bits cannot have changed. On at most m≤18
queried sites, `color_price` bounds n by the corresponding
entry of the original ink grid. This part does not require a
capacity bound. It does not assert a uniform lower bound on
black misses alone. No release cache code or new search is used.

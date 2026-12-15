# Adaptive patches: compact obstructions and critical budgets

Use `import CriticalUniform`, namespace
`LangtonsAnt.RangePower.Root.Adaptive`. Let V(A,t,n) count with
multiplicity the queries in A at times 0 through n−1 from state t.
The patch may be selected retrospectively but is constant on each
window. Parameters m,a,b are natural, with **b positive**.

## Uniformizing individual bounds

The following conditions are equivalent:

1. A strict uniform gap: some D>0 and N give
   D·a·V(A,t,n) + n ≤ D·b·n for all boards, all lists of at most m
   entries and all n≥N (`Uniform`).
2. For each individual canonical state t and duplicate-free patch A
   of at most m entries, some constant K **depending on both t and A**
   gives a·V(A,t,n) ≤ b·n+K for every n (`mild_iff`).
3. Each such pair has even one n with a·V(A,t,n) < b·n
   (`deficit_iff`).

Canonical means at the origin facing north. Here it is important to
include **arbitrary**, possibly infinitely supported, initial boards.
This is not a replacement of the compact limit by a finite seed.

If the gap fails, there is a single canonical t and a single fixed A
with a·V(A,t,n) ≥ b·n at **every** prefix (`no_uniform`). The proof
first cuts windows at short failing prefixes. It then extracts a
joint limit of normalized board snapshots and patch indicators. The
cardinality upper bound passes to the limit, even if some entries
escape to infinity.

## Common absences

Such a pair has unbounded prefix surplus immediately before long
blocks missing the **entire** patch. More precisely, for every d>0
some i>0 satisfies

    i+d ≤ floor(a·cap(m,d)/b) + 1,
    a·V(A,t,i) ≥ b·i + b·d,
    V(A,run(t,i),d) = 0.

Here cap(m,d) is the explicit no-gap cap from AdaptiveCap. The same
conclusion already follows by testing prefixes only through that
deadline (`Tall.swing`). For any U,K,d one can instead ask for i>U,
surplus strictly above K and a common miss of length d (`Full.late`).

## Minimal failure

Suppose m entries have the gap with parameters D,N but m+1 entries
do not. The obstructing patch then has exactly m+1 distinct entries,
all within the first N+1 queries, and for each p in it,

    n ≤ D·a·visits(t,n,p)  for every n≥N.

This follows by deleting p and applying the smaller-budget estimate.
It coexists with the common absences above (`critical`). A successful
affine test at budget m supplies explicit D,N (`critical_check`).
For the m+1 decision about a strict gap it therefore suffices to test
for a deficit prefix on patches of exactly m+1 different points that
contain the initial position and occur among those first N+1 queries
(`first_budget`, `first_check`). This does not bound the deficit time.

## Windows of a single orbit

Analogues `no_along`, `echo_mild_iff`, `echo_deficit_iff` and
`critical_echo` use the **recentered limit states** of a given orbit.
A limit state agrees on every requested finite observation with
arbitrarily late snapshots translated and rotated to canonical pose.
There is no assertion that it occurs exactly as one of those snapshots,
nor that the patch has a single absolute location across windows.

These are equivalences and conditional structure results. No claim
is made that any particular positive rational threshold fails, or
that a critical budget exists.

## Replay

Use Lean 4.36.0 with compiled `AdaptiveCheck` and its dependencies
in an absolute colon-separated search path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script rebuilds seven modules with warnings fatal, checks two
entry-point types and compares 31 axiom reports.

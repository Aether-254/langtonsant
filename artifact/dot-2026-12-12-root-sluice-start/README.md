# Exact quiet startup and the largest initial numerator credit

Import `QuietStart` and open
`LangtonsAnt.BlackCountBound.Sluice.Start`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` on absolute compiled paths for
`QuietWidth` and its transitive dependencies. The script builds
fresh copies and compares all public theorem axiom reports.
Check sources with `sha256sum -c SHA256SUMS.txt`.

## Exact startup profile

Fix W>0. There is **no** lower bound on the starting time a.
M and E are the black cache miss and black eviction counters on
the same n transitions [a,a+n). Quiet means M+E=0. A transition
at t sees the previous min(t,W) queries, not a fictitious padded
history. The window has n+1 snapshots including its endpoints.

* `complete`, `finite`: a quiet interval of length n at the
  prescribed a is possible iff n≤P(W,a), where P=`peak`.
  A maximizing finite seed can be chosen with at most a initial
  black sites, all queried before time a. Every black site still
  present at a is then in the cache. On this witness the next
  transition, at a+P(W,a), evicts one black site without a miss.
* `mono`, `uniform`, `filled`: P(W,a) is nondecreasing in a,
  never exceeds the full-history quiet maximum Q(W), and equals
  Q(W) for a≥W. Thus startup does not increase the worst case.
  Q(0)=0 is the previous width-law coding convention only;
  no zero-width dynamical claim is made.
* `blank_iff`, `blank_end`: the blank board maximizes the quiet
  prefix from a=0. Its first event is a black eviction at t=P(W,0),
  not at P(W,0)−1.

For 0≤a≤W, let x range over legal a-read words. Append W−a
least-ink predictions to x without dropping letters; call the
result grow(W−a,x). The exact formula (`early`, `attains`) is

    P(W,a) = W−a + max_x reach(W, grow(W−a,x)).

Before W, eviction is impossible. No miss forces each prediction,
and the covered finite model of x realizes these predictions.
At time W all its black sites are recent, so the earlier exact
full-width replay applies. To move an extremal witness from a
to b with a≤b≤W, prepend b−a actual inverse steps. Any additional
early black eviction would require an initially black site not
queried by the covered a-read prefix. This proves monotonicity.
For later starts, rebase full histories before doing the same
rewind. No condition is imposed on the prepended transitions.

## Event and population estimates

Let d≥Q(W)+1 and c≥0. At the **fixed** starting time a,

    floor((n+c)/d) ≤ M+E  for every board and n
    iff  c + P(W,a) < d.

`invoice` first proves n ≤ P(W,a)+(Q(W)+1)(M+E); for necessity
take the maximizing quiet window. In particular `exact_credit`
gives the largest numerator credit at d=Q(W)+1 as
`credit W a` = Q(W)−P(W,a). The unshifted bound simultaneously
for every a has least positive denominator Q(W)+1 (`all_optimal`).
No smaller-denominator classification at an individual early
start is asserted.

Retaining the exact live-cache change makes the finite population
inequality equivalent to the corresponding event inequality.
`population_optimal` and `population_credit` give the same sharp
credit on finite boards. With B_t the black population and L_t
the live-cache population, `prefix_bound` at a=0 reads

    B_n ≥ B_0 + L_n + floor((n+credit(W,0))/(Q(W)+1)) − 2M.

The initial live population is zero. This is a signed estimate,
not a monotonicity assertion about black population.

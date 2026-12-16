# One-exception criteria on arbitrary boards

Import `SignTraceRemote`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute
compiled paths for `SignCrossFrequent` and its dependencies. Four local
modules are rebuilt in a fresh directory and their axiom audit compared.
Verify with `sha256sum -c SHA256SUMS.txt`.

## Both tests

A black site at cut n is active if queried at or after n, including the
query at n. Supply means finite initial active ink, not necessarily
finite support. Moves means some positive translating period.

On an arbitrary board each of the following is equivalent to
**Supply and Moves**:

* Spatial (`arbitrary`): for some R,L,T every block of L+1 cuts starting
  at n≥T includes a cut with at most one active site outside the closed
  radius-R square about the current head.
* Temporal (`temporal_iff`): for some M,L,T every such block includes
  a cut u with at most one active site not visited among the queries
  [u,u+M). M=0 is allowed.

The exceptional site is allowed to vary between cuts. At one spatial
witness cut n with radius R, the active sites are covered by precisely
that square together with one extra slot x (`single_iff`; the slot may
be unused). Prepending the sites visited in [0,n) covers **all initially
active sites**, so their distinct count is at most n+(2R+1)²+1
(`Single.initial`, `Single.backward`, `Single.price`). A temporal
witness works spatially with R=⌊M/2⌋ by alternating axes.
These conditions involve future activity; they are not finite recognition
algorithms.

If the conjunction fails, for every requested start bound, radius and
block length, some later block has **two fixed distinct sites**
simultaneously remote throughout (`complete`), or similarly delayed
for the time test (`delay_pair`). When Supply itself fails, any specified
start works for the remote pair (`missing`); previous visits are not
asserted in that case. Failure of either test alone on an infinite board
does not exclude motion.

## Conditional phase adapter

Assume P>0 and `Stable s P`: each fixed horizon of the moving reset
metric has an eventual P-period, with horizon-dependent start. Spatial
and temporal tests now characterize Supply and eventual **P**-translation
(`periodic`, `either_test`). Under Supply, no P-translation is equivalent
to arbitrarily late blocks with labelled crossing records (`phased`).

For each requested T,R,L, the chosen pair has consecutive visits
(i,j) and (k,l), T≤i<k<j<l, to two distinct sites. The same pair
works throughout the L+1 cuts n,…,n+L. The departure labels i mod P
and k mod P are **terminal** in the persistent return order; the
future-visit labels j mod P and l mod P are **initial** (`roles`).
These are time residues, not site names. Distinct sites do not entail
distinct labels. Same-role labels in a common chain must agree
(`terminals`, `initials`); equality of opposite roles would force
a singleton component (`mixed`). No assertion is made that any given
coincidence pattern actually occurs, or that different blocks share
the same sites or phase labels.

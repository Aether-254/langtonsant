# Uniform active-count estimates before translation

In `LangtonsAnt.Bilateral.Active.Window`, a site is active if
currently black and queried at a nonnegative lag (including zero).
A low timestamp for k has at most k active sites. A pre-onset
timestamp is one whose suffix is not already translating with
some positive period and nonzero drift. This second restriction
is automatic on a nontranslating trajectory.

## Finite interval statement

Fix k≥0 and L≥1. Choose **one** constant C depending only on k,L.
If over the first L positions of **every** possible source there
are at most W low times for k, then on every possible source and
every [b,b+n), any duplicate-free sample of z pre-onset low times
for k+1 satisfies

    z ≤ C + W·ceil(n/L),
    L z ≤ W n + L C + W (L−1).

The statements `envelope` and `affine` place the choice of C
before W, the source, the interval and the sample. No initial
support bound is required. The first term need not be effective;
the finite deadlines and hence the finite roster are existential.
These estimates alone are not assertions of eventual absence.

## Finite tree and deadlines

Turn each sampled state to north at the origin. Start the tree at
the blank template; at a node retain a duplicate-free mask of
sites active on the actual state. The node uses a literal finite
template. Each of its first L snapshots has finitely many active
sites, so each one has a finite future query deadline. Use a common
deadline N. Three possibilities:

1. Full future match. Retain the entire tape as a finite-roster
   label, independently of unqueried ink on the actual state.
2. First disagreement at t<L+N. This must be a fresh actual black
   site not in the mask. Branch over the finite visit list through
   that horizon, adjoining one newly charged active site. The cap
   k+1 bounds the depth. No effective stabilization test is used.
3. First disagreement at t≥L+N. Every active mark at lag j<L on
   the template is witnessed in the shared prefix. The first
   disagreement supplies a separate actual active site at that
   lag, still black and not queried earlier. Therefore each
   actual low time for k+1 in that block is low for k on the
   template. Only this finite-window inequality is transferred,
   not the pre-onset predicate or any infinite continuation.

On a fixed orbit no two pre-onset timestamps can carry the same
full tape label: equality would force immediate translation from
the earlier one. This costs at most the roster length C over the
whole orbit, even if samples and starting times are unordered.
Among the other samples in each nonempty L-block, use the earliest
one to cover the remainder by its own L-step template. Empty blocks
cost nothing. A final partial block uses the same W, and n=0 needs
no block. This proves the asserted ceiling and additive endpoint.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveLabels`, `ActiveDescent` and their dependencies. Both
modules are rebuilt and all 18 theorem axiom reports compared exactly.

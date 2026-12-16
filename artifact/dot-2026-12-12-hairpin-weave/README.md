# Exact clocks and offset for disjoint hairpin strips

In `LangtonsAnt.Bilateral.Hairpin.Weave`, jointly prescribe:

* T, the number of bridge steps between the ordinary endpoints;
* A and B, the **least** pose translation onset times starting
  from s and from `returning s T = reverseC (run s T)`, respectively,
  allowing all positive periods and all drifts;
* D, the absolute difference of the two lower transverse levels
  in the **same** absolute coordinate system of hairpin-separation.

The hypotheses defining the two outward standard tails are those
of `Plane.Joined`: they start at `reverseC s` and `run s T`, have
the same 104-step outward displacement, and each occupies exactly
eleven consecutive transverse levels. The ordinary forward-time
velocities of the incoming and outgoing tails are opposite.

## Joint criterion

For **D ≥ 11**, i.e. disjoint closed level intervals, simultaneous
realizability is equivalent to all five conditions below:

    A ≤ T,    B ≤ T,    A + B ≥ T + 3,
    D odd,    D ≤ t + 7 + (t mod 2),    where t = A + B − T.

* `necessary` uses no support hypothesis and is valid even below
  the disjointness threshold.
* `spectrum` gives the equivalence on finite-support boards.
  `core_case` constructs exact clocks t,t before padding. The path
  makes a longitudinal detour of controlled length between the
  fixed entry and exit phases, retaining the requested transverse
  price. Endpoint mask separation and a short list of absent sites
  prove the construction for **all** parameters, not just a finite
  sample.
* `unrestricted` gives the same equivalence when the starting board
  is arbitrary. `finite_replacement` transfers existence to a finite
  board, retaining the four numbers, not necessarily the same cells
  or poses. `exact_clocks` specializes to A = B = T.

The equivalence does not prescribe signed order, absolute positions,
headings, individual phases or initial support size. No converse for
overlapping strips or universal capture claim is made here.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinGap` and its dependencies. Both local modules are rebuilt
and the 43 theorem axiom reports are compared exactly.

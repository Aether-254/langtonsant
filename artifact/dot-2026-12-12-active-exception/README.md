# Where a lone escaping active mark must lie

Work in `LangtonsAnt.Bilateral.Active.Exception`. Assume all of:

1. s has no translating suffix with positive period and nonzero drift;
2. cofinally often, ≤ k active marks are present at a snapshot;
3. `Debit.Floor k`: every **finite** nonstandard orbit has at least k
   initial active marks.

No assertion is made that these conditions occur. Use one cofinal
subselection and its fixed finite core in the moving frame supplied
by `ActiveCompact`. At each selected snapshot n, recenter on the head
and turn the heading north. The marks of the core persist; every
extra active mark escapes every fixed finite region. The core has
strictly fewer than k black sites and is standard **by condition 3**.

## The alternative

`cofinal` and `dichotomy`: either the core has ≤ k−2 black sites
(written without truncated subtraction), or it has exactly k−1.
In this second case the following holds for any fixed protected
canonical entrance `EntryAt` of the core at time a, heading d and
origin x in its moving frame (`ray_of_entry`).

At all sufficiently late selected snapshots there is exactly one
extra active mark. It lies at

    world d x (cyclePos(49) + m·(−2,−2)),

and the first different read occurs at time a + 104m + 49 **from
that snapshot**, with m ≥ 18. Both m and the distance to this point
tend to infinity along this one selection. The actual path agrees
with the core to and including the pose at the contact. There the
core reads white, the source reads black, and their next headings
are opposite. The extra mark can change with n.

This is a necessary condition. It does not claim that phase 49 fails
to recover or that any nonstandard trajectory exists. The proof
uses the original 22 first-visit phases, `fresh_phase_recovers_late`
on the other 21, and exact path preservation after removal of all
inactive marks. No new finite phase checks are involved.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveSparse` and its dependencies. Both local modules are rebuilt
and all 11 theorem axiom reports compared exactly.

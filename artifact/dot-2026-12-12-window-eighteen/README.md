# Sparse exterior snapshots reveal a bad reversed subpattern

Fix any finite list `xs` of sites. At each sufficiently late time,
retain just the actual board on these sites, whitening the rest
and keeping the pose. If this cropped configuration is eventually
standard in **reverse pose**, there must be at least 17 distinct
black sites outside the list. If exactly 17 remain, at least one of
those **present** sites, added back to the crop, makes the reverse
comparison nonstandard (`AtWindow.reverse_window`).

Equivalently, if both the crop and every extension by one present
exterior black site have standard reverse comparisons, there are
at least 18 exterior marks (`AtWindow.reverse_plus_one`). Covers
need not be duplicate-free. The time cutoff depends on the initial
state and window, not on the current pattern, head or cover.

This is not an assertion that either standardness test always holds.
No singleton classification is imported. The unconditional lower
bound outside arbitrary finite lists remains 16.

## Proof

If a violation were cofinal, select a constant pose and a maximal
persistent collection of marks **among those violating times**.
Shrink the cap once the window stabilizes, charging the actual
persistent interior size plus the exterior allowance. Any such
persistent core must fail the eighteen-mark excess criterion.
At a sufficiently late selected time there are sixteen distinct
marks outside both the window and the entire core. Removing those
leaves at most one exterior mark of the core. Keeping exactly those
remaining persistent marks along with the window reconstructs the
core at that very time, yielding the required nonstandard witness.

The selection and accounting are independent of which core criterion
is used. `AtWindow.expose` allows any predicate with a proved lower
bound on the excess of good clusters.

Use Lean 4.36.0 and run `bash check.sh` to replay dependencies, these
four modules and the exact axiom audit.

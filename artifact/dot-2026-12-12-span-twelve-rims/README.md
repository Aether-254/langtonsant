# A nonstandard span-twelve tail must touch both rims locally

In any finite-support orbit eventually confined to a diagonal strip of
span twelve, take a sufficiently far fresh east cut X after the
confinement time. If the trajectory is not eventually standard and
reaches X+13, its observed window from X−1 to X+13 must contain visits to
**both** exact rim levels. The conclusion uses the checked thirteen-column
window proof, not heuristic sampling.

For a positively translating diagonal tail with horizontal displacement m,
every cyclic block of 15 horizontal residues must meet each of the two
rim-phase sets. In particular each rim has at least ceil(m/15) phases per
period. This restricts span-twelve candidates; it does not classify them.

For an initially white rim cell away from the initial head, its bit is black
exactly when it has been visited before the observation; all such visits
read white, so two visits are impossible. A nonstandard span-twelve
trajectory must have horizontal arrivals on both rims (otherwise it trims
to a proved case). Consequently the necessary rim visits leave two visible
black cells just after the observed crossing. This permits a mask-only
pruning test under the exact stated confinement and freshness hypotheses.

Verify after completing the short-window package in the same workdir:
`bash artifact/dot-2026-12-12-span-twelve-rims/check.sh /absolute/certified-workdir`.

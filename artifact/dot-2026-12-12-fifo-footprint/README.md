# A support budget for synthesized FIFO seeds

A list of `n` supplied launch heights and period budget `P`
constructs a seed whose black sites admit a covering list of
length `P*n`. The covering list may contain repeats or
white cells. This bounds, but does not give the exact size of,
the distinct black support.

Use `seed_cover` in module `FoldFootprint` (namespace
`LangtonsAnt.FreshPieces.Fold`) for arbitrary input lists.
If the finite decision test `possible v P` accepts, then
`possible_seed_cover` supplies a translating state with an eastern
tile and support at most `P*bound v P`, using the exact existing
launch-list quota. The trace of each capped build excursion
contributes at most P sites, and resetting the launch head
changes no board cell.

Replay with Lean 4.36.0, precompiled `FoldExact` and its
transitive dependencies on `LEAN_PATH`:
`bash check.sh "$prior_olean_paths"`.

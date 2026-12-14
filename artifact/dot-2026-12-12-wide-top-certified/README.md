# Checked shallow and upper-side 132-tick reduced scans

This packet contains the 116 checked shards for both shallow
searches and the ordinary upper-side search. It exports
`RankPorts.wide_checked_shallow`,
`RankPorts.wide_checked_upper`, and
`RankPorts.wide_shallow_cover` from `WideTopCertified`.
These are the separate completed queries in the 132-tick
budget, not a claim that the lower-side query is already
certified or that every such cycle fits span thirteen.

`WideRoots` contains the remaining query as a definition only;
nothing in this packet asserts its result. The alternative
upper charge chart is in `wide-chart-certified`.

With Lean 4.36.0 and the precompiled `balanced-clock` modules
and transitive dependencies on the module path:
`bash check.sh "$prior_olean_paths"`. Every leaf is a
kernel reduction, with no native decision proof.

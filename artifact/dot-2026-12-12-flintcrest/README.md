# Interior splicing for the three-cell diagonal clock

Import `FlintCrest`. Dependencies: `FlintCertified` and `VaultCrest`.
No additional search is involved.

For a consistent word translating by (3,−3),
`LangtonsAnt.RankPorts.Vault.crest_width` gives both

    4W + 70 ≤ P,             14W + 166 ≤ 3P,

where W is its x+y span. `crest_physical` controls the exact transverse
span of every finite-support translating tail with both absolute drift
coordinates equal to three. `crest_difference` gives the newer bound on
the transverse difference of any two tail positions, with either sign.
These are necessary inequalities for full translating periods.

The reusable `OddTransit.Flint.mass_gap` and `splice` apply whenever
two neighboring cuts have total mass equal to the visit count on the
interposed level. `mass_telescope` keeps the end charges explicit.
At W≥16 the certified lower eight cuts cost 29 and the ninth costs
at least one more. The upper seven cost at least 36. The middle gap
costs seven thirds per cut up to a loss of four thirds in total:

    3P + 8 ≥ 6(30+36) + 14(W−16).

Since P is 2 modulo 4 and W is even, the overhead 164 rounds to 166.
At smaller widths the original 4W+70 bound suffices.

Run `bash path/to/check.sh .` from the repository root with Lean 4.36.0
or `bash path/to/check.sh --direct` with both dependencies on LEAN_PATH.
The check verifies hashes, performs a clean build in a temporary directory,
and audits the public theorems for axioms.

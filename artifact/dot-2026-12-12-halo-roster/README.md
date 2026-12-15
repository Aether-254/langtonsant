# Short periods after the global three-axis exclusion

`LangtonsAnt.MidPeriod.halo_roster_below_148` says that a finite-support
translating tail of positive period below 148 is either the standard
104-step highway, or a signed two-cell diagonal translation of period
136, 140 or 144. The consistent-word form gives the same remaining
candidate periods. This does not assert existence of any candidate.
Of the unresolved periods, only 136 is below 140.

For canonical two-cell diagonal displacement and span at least 18
with period at most 144, `Wide144Roster.exact_roster` forces span 18.
Writing the two disjoint nine-cut charges as (upper, lower), the
possibilities are (32,38),(33,37) at 140 and
(32,40),(33,39),(34,38),(35,37) at 144. The two faces on the middle
row must also be compatible and their parity accounts are fixed.
This supplementary classification makes no Dusk premise.

Use Lean 4.36.0 with prebuilt HaloCertified, Exact132Verified,
NextBand, TwinCertified, TwinCuts, WideTwinBridge, RankedShape and
transitive prerequisites on LEAN_PATH. Check each local module and
compare its recorded axiom report.

`HaloComplete` assembles a conditional final extension: verifying
that the canonical two-cell words at 136, 140 and 144 each have
width at most 13 suffices to classify **every** positive period below
148 as standard 104. This also gives the eventual read-period and
consistent-word forms. The three width premises are not claimed here.

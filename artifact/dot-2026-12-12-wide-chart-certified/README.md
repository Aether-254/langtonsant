# Checked 132-tick upper charge chart

`DeepChartCertified` exports `wide_deep_chart_alone`, certifying
`WideChart.verify WideChart.data 9 start = true`. Together with
`WideChart.verified_top` and the empty-root entry, this covers
the upper-side prefixes of cost at most 27 and proves that such
a prefix has depth at most eight. The older rank-chart packet
defines and proves soundness of the checker.

The 65 shards are ordinary Lean kernel reductions. This is
a checked upper chart, not the separate whole-width or
short-period classification. The companion lower-side search
is independent of the conclusion here.

For Lean 4.36.0 replay `bash check.sh "$prior_olean_paths"`,
with the compiled balanced-clock and rank-chart packets and their
transitive dependencies. The command performs a clean serial
build; the leaf reductions can take tens of minutes.

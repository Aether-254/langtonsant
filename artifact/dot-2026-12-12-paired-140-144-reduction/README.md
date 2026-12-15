# Two-cell diagonal period reductions at 140 and 144

For the two-cell diagonal displacement at these periods the prior
wall inequality leaves only widths 14, 16 and 18 above 13.
Paired140CutBudget.checked_span and Paired144CutBudget.checked_span
prove width at most 13 if the stated finite checks are accepted.
The width-14 check selects a wall by complementary seven-cut charges.
The width-16 and width-18 checks use an upper-wall cap from the lower
nine-cut minimum and intervening gap reserve. Clock shifts are exact.

There are six roots per horizon: upper and lower shape chart, upper and
lower width 14, upper width 16, upper width 18. The interpreted preflights
found no unmarked partner or surviving branch. See preflight-counts.txt.
This proves the sound reduction, not the numerical premises; neither
period is ruled out yet. The separate 136-step case is not covered.

Use Lean 4.36.0 and bash check.sh PRIOR_PATH OUTPUT [--preflight].
Prebuild WideReserve, WideRelabel, WideVisitToll, WidePairGap,
WideSeamReserve, BulkGuarded, RankedAtlas, ChartWork, WideTwinBridge,
TwinCuts, TwinCertified and their transitive prerequisites. The optional
preflight reproduces the interpreted traces and proof partitions. Those
partitions must still be checked by Lean's ordinary kernel.

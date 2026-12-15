# Symbolic paired-wall reduction for period 148

Import Paired148Symbolic. The common checked proof of the horizon-136
shape atlas gives the horizon-148 shape cover as well, via
SharedChart.from136_to148. The import contains the complete symbolic
soundness of the signed paired cut-budget check for the next horizon.

To force transverse width at most 13 for a consistent (2,−2) word
of period 148 that is known to have width at most 16, the hypotheses
are exactly both width-14 checks and one width-16 upper check.
For a weaker initial cap of 18, it suffices to add the single
width-18 upper check. Both variants leave the width cap and the exact
numeric checks as explicit inputs. No period 148 is ruled out here.

The file groups the symbolic modules (Sight, Budgets, Coverage,
Chart, CutBudget, Replay, Bridge, SharedChart) in one compilation
unit to eliminate queue overhead. The prerequisites are the earlier
wide-word/twin tools, shared-chart-136, and Shared27Data.

Run bash check.sh <absolute-precompiled-LEAN_PATH> with Lean 4.36.0.

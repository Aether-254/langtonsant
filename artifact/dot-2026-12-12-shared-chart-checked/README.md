# Kernel-checked two-sided shape chart at horizon 136

The contents of this packet establish the shared atlas used by the
paired-wall reductions. Fixed136Roots and the selected Fixed136Job
files are the original individual Lean computations. Chart136Pilot
and Chart136Combo bundle the exact remaining theorem declarations;
no theorem body is changed. The final Paired136ChartOnly joins these
reductions for both signs, and certified_chart turns them into
semantic coverage.

Via SharedAtlas136 and SharedAtlasLater from shared-chart-136,
the checked shape chart can be reused at horizons 140 and 144.
The separate exact cut-budget trees for those periods and for 136
are not part of this packet. This is not an exclusion of period 136,
140, or 144.

Run bash check.sh <absolute-precompiled-LEAN_PATH> with Lean 4.36.0.
Supply compiled dependencies including ChartWork and Paired136Data
and their transitive modules from the earlier shared-chart-136 artifact.

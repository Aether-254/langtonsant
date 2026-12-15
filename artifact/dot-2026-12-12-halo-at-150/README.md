# Necessary launch budgets at period 150 with east drift three

Import `HaloAt150`. The statement assumes a physical periodic tail
and finite initial support. Shift to the start of the tail and rotate
so the component of magnitude three points east.

The three far eastern entry counts have total 39 at P=150. There is a
fresh initial cut whose three consecutive counts (A,B,C) either are
(13,13,13) or satisfy A≤12, B≤17, 2A+C≤39, and 3A+B≤50.
This splits the next verification target into a balanced case and
the previous type of cost-selected launch with slightly larger caps.
For a launch across the selected cut, the translated entry one period
later reserves one further east entry at the cut three columns ahead.

This does not reject P150 and neither case is asserted to occur.
The earlier Halo certificate excludes P<150, not these new cases.

Run `bash check.sh <absolute-precompiled-LEAN_PATH>` with
Lean 4.36.0 and compiled `HaloBounds` and dependencies.

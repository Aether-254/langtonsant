# Exact streaming implementation of the asymmetric detector

The asymmetric 17-column capture test runs in one trajectory scan
with a hash-set board. For each rotation, the running cache keeps
only the minimum and maximum weight seen in each visited column.
A query combines the lower bound over 24 columns with the upper
bound over 18, without retaining or rescanning the traversed path.

`query_eq_asymFast` proves exact equality to the reference asymmetric
checker at every time. `seek_exact` identifies the first successful
observation within budget; `seek_standard` proves eventual acceptance
if and only if that finite seed eventually has a standard tail.

In the executable blank-board regression, the asymmetric search first
accepts at **12,232** steps. The symmetric span-13 search with the same
17-column advance first accepts at **12,544**. These are regression
values, not bounds on arbitrary seeds or a universal capture proof.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `TwelveAsymFast` and `WindowHash`.

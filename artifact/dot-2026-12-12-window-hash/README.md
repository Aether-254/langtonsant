# Hash-set implementation of the streaming detector

This executable uses a hash set for black cells and computes the four
initial extreme columns just once. It uses the same certified four-view
streaming observation as the list-board version.

`Head.step_exact` proves the interpreted set update is the original ant
step. `seek_eq` proves exact equality with the verified streaming search
on every finite board, for every window size and time budget, including
seeds with duplicate entries. Thus all the existing soundness,
completeness and first-hit theorems transfer by rewriting.

The smoke test compares the blank-board searches through 15,000 steps.
They first agree on a 13-span/18-column witness at time 12,638. This
timing test is not a replacement for the Lean proof or a bound on other
seeds. On one run, the hash-set search was 0.44 s versus 1.58 s for the
list-board search; wall time varies by machine and load.

Run `bash check.sh <compiled-WindowOnline-LEAN_PATH>` with Lean 4.36.0.

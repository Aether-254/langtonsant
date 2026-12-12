# Upper speed from fresh record deadlines

A finite checked ant-launch search and its trajectory bridge prove that for
every finite-support run there is C such that 15(|x_n|+|y_n|) ≤ n+C at all
times, without assuming eventual periodicity. A translating tail of period
P and drift v therefore satisfies P ≥ 15‖v‖₁. For a diagonal displacement
(m,−m), this is P ≥ 30|m|. These are upper bounds on speed, not lower bounds;
they do not imply eventual translation or establish the general conjecture.

Run `bash artifact/dot-2026-12-12-record-speed/check.sh .` from the repository
root with Lean 4.36.0. The certificate and its semantic bridge are checked
in Lean, and the public theorem axioms are listed in `axioms.txt`.

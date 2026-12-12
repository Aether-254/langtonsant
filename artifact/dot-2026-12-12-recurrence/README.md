# Recurrent-cell geometry without finite-support assumptions

A recurrent cell is visited at arbitrarily late times. For Langton's ant,
a recurrent cell has at least three recurrent neighbors. Thus the transient
cells (those visited only finitely often) satisfy the two-neighbor closure
rule. Connected transient components fill their bounding rectangles.
If there is a fully transient column and there are recurrent cells, two
adjacent entire columns must be recurrent. In particular an arbitrary
coordinate cross consists of transient cells exactly when every cell is
transient. These statements restrict non-escape without claiming that
non-escape is impossible.

Verify using Lean 4.36.0:
`bash artifact/dot-2026-12-12-recurrence/check.sh`.

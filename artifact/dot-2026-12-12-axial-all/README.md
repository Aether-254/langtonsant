# Every axial translating period is at least 108

The two-cell cap-12 certificate and global 34-clock rule out
all axial translations through period 105 regardless of displacement.
The exact public bound in `AxialAll` is **108**.

Thus a short translating period through 105 must either have
two-cell diagonal drift or be the single signed/permuted (3,1)
case at period 102. The latter is further constrained by
`PeriodCutHistogram`: for each of the three horizontal residue
classes, the cyclic trace has exactly nine east and eight west
crossings, measured by destination and source columns respectively.
The identity transports finite crossing counts to cyclic phases.

These are necessary conditions, not a claim that a period-102
oblique example actually exists.

Run `bash check.sh <LEAN_PATH>` with precompiled
`TwoAxialObstruction`, `Oblique102` and `DiagonalColumnPeriodBound`.

# Exact position-only and fixed-phase onset pairs

Import `PositionPairs`. Namespace: `LangtonsAnt.Oblique.Clock`.
The first positional onset t permits **any** positive lag Q and any
displacement, asking only that position translates forever from t.
The fixed-phase onset U is the first `StandardHighwayFrom`.

## Complete spectrum

`position_spectrum` proves that a finite initial coloring realizes
exactly these two first onsets if and only if

* t = 0 and 0 ≤ U ≤ 104; or
* t > 0 and U − t is one of the 22 offsets

      3, 8, 24, 25, 26, 27, 28, 29, 30, 31, 34,
      35, 36, 37, 38, 45, 56, 97, 98, 102, 103, 104.

Given the first physical onset T (position and incoming heading),
`positional` identifies t = T − 1 with subtraction truncated at zero.
The separate zero row combines T = 0 and T = 1. In the positive
row the offsets are the physical-to-canonical offsets shifted by one.
Sufficiency uses the actual realizations from the onset-pairs packet.

`position_rewind` gives a sharp uniform rule: **every** canonical
certificate at any U, not necessarily minimal, implies a position-only
104-step translation from U − 3; any greater fixed rewind fails already
for a finite coloring. `fundamental_standard` and `standard_starts` link
the physical and canonical minima to the primitive clock and classify
all later canonical starts. They do not assume the board is finite.

## Blank board

`blank_pair` and `blank_position_pair` identify the blank run with
(T,U) = (9977,10000) and (t,U) = (9976,10000). Its largest rewind
from U = 10000 is exactly 23 physically or 24 for positions alone.
`blank_last` connects the offset 23 to the last-visit test at guide
index 80 in the independent onset-pairs proof.

Run `bash check.sh` for the manifest, Lean 4.36.0 rebuild and axiom
audit. These classifications concern possible onset pairs once a
standard future exists, not the general highway conjecture.

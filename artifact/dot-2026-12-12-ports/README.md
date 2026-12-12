# Fresh east and south records at the edges of a width-ten diagonal strip

For a finite-support run confined to B ≤ x+y ≤ B+10,
sufficiently far fresh east records can only enter at relative heights
4, 6, 8 or 10, and fresh south records only at relative heights 1, 3 or 5
(including the additional geographic side conditions in the theorem).
The associated first excursion visits two white cells and immediately
retreats over the same cut. This excludes extreme ports and constrains
the crossing language without assuming periodicity or a known read word.

`Corner.lean` checks finite triangular masks in the kernel; the trajectory
bridge is `tight_record_ports` in `TightRecordPorts.lean`. Verify with
Lean 4.36.0: `bash artifact/dot-2026-12-12-ports/check.sh`.

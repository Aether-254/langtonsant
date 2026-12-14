# Exact short three-cell diagonal exclusions at widths 16 and 18

Import `Crest138Width16Verified`. For a consistent cyclic word at exact
period 138 with displacement (3,−3), its x+y width cannot be 16.
The soundness bridge is in the companion width reduction. This leaves
width 14 unresolved by this packet and does not claim any exclusion of
non-diagonal displacement at period 138.

The **same** numerical check also excludes width 18 for every period
up to 146 at this displacement. Each of the first nine lower cuts has
at least as much upper-wall charge behind it as in the period-138,
width-16 case after accounting for the added four units of half-period
budget. No additional matrix enumeration is needed. Combining this
exclusion with the earlier Crest inequality leaves width at most 16
for those periods, and the separate width-16 check leaves at most 14
at period 138.

The nine-cut verifier is discharged by 27 ordinary kernel-checked
partitions and an independently checked join. The untrusted generator and
interpreter traces merely select the partitions. The proof depends on
no native decision oracle.

Rebuild with Lean 4.36.0:

    bash check.sh "$prior_olean_paths" /new/build/path

The prerequisite path must include the compiled `Crest138Work` and `CrestWideReuse` from
the companion width reduction and its dependencies. The script
verifies the source manifest, rebuilds the proof in the given work
directory, and checks the recorded axiom report. Use a fresh directory
when changing precompiled prerequisites.

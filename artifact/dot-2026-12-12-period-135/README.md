# Periods below 136 on a finite-support ant

The only positive physical translating period or eventual read period below
136 is 104, and it implies the standard highway. Likewise, a consistent
cyclic read word of positive length below 136 has length 104.

Import `Exact132Verified`. This extends the below-132 certificate and does
not classify period 136, assert periodicity for arbitrary initial boards, or
prove the general highway conjecture.

## Exact period 132

The shorter-period drift roster leaves only signed diagonal displacement
`(2,−2)` up to symmetry. The two-wall charge bound and certified upper
seam exclude widths at least 16; width 14 is the only width not already
handled by diagonal capture. At width 14 the two seven-cut masses sum
to 66. If the upper mass is at most 34, the existing upper query applies.
Otherwise the lower mass is at most 31. The exact-width lower query
takes that budget and tests the remaining continuation against the
certified upper charge chart. Every leaf and the composition of the
220 partitions are checked by Lean; the external trace used to split the
work is not trusted or required to replay.

## Replay

With Lean 4.36.0, run `bash check.sh "$prior_olean_paths" /new/build/path`.
Use absolute prerequisite paths. Direct dependency packets include the
below-132 certificate, odd-transit, rank-chart, wide-chart-certified,
wide-top-certified, twin, and short-width-roster. The build directory is
resumable; use a fresh one if changing prerequisite builds. Kernel replay
may take substantial time.

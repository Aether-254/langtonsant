# Balanced padded clocks and resumable rank checks

A period with displacement (2,-2) can use the balanced clock

    C(i) = paddedTime(i) - (H/2) x(i).

Within each of the two lanes the adjustment from the conventional
clock is constant, so the order and four-tick gap are unchanged.
The incoming seam is still the only exceptional edge. A horizontal
edge's shift is now 1 ± H/2, regardless of the lane, rather than
occasionally 1 ± H. Every symbolic transfer fits the same packed slot
format as before, even for horizons through 148. Exchanging the lanes
now leaves the clocks unchanged.

The numerical scanner in this packet uses H=132 with top and bottom
seven-cut quotas 34 and 31. `wide_span_of_checks` is a fully verified
conditional reduction: the two cheap checks and two full checks
suffice to bound the layer width by 13 through period 132 in this
drift. **The numerical kernel certificates are not included in this
packet.** It does not claim the additional period exclusions.

The optional generator traverses the Boolean conjunctions to choose
a resumable partition. The `Work` type allows independently checked
jobs to be composed without trusting the traversal or any results
it prints. To generate job sources after building the modules, run
`python3 generate_wide.py` with the compiled modules on `LEAN_PATH`.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
`RankedSeven`, `RankedProject`, `RankedAtlas`, `RankedPartition`,
`RankedPeek` and `BulkCorrect` and their dependencies.

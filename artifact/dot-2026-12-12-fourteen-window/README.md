# A local strip detector with arbitrary western excursions

Import `FourteenWindow`, namespace `LangtonsAnt.Fourteen.Window`.
This extends `FourteenCapture` in the span-14 driver. The finite controller
`Control q` is an explicit premise. Nothing in this package certifies the
numerical table or claims unconditional span-14 or span-15 capture.

Let λ = x−y, w = x+y, and c = 2X−B. Suppose the initial λ is less
than c−6, the initial board is white on the portion of B ≤ w ≤ B+14
with λ ≥ c−6, and the arrival-axis parity is aligned as in the theorem.
Up to reaching λ = c+2q, require the trajectory to lie in that band
only while it is on one of the q+4 levels

    c−7, c−5, …, c+2q−1.

`capture_slices` proves eventual standard translation given the controller.
`capture32` specializes to 36 guarded levels, conditional on `Control 32`.
At the other levels within the window, the needed height bounds follow
from parity and the adjacent step. Positions to the west of the window
do not need a band bound; the initial ant may be outside the band.
`capture_odd` also accepts the weaker exact visible-tape and observer-triangle
whiteness condition `Clear X B`.

The companion module `FourteenWindowPairs` treats a fresh aligned width-16
window. If the passage is nonstandard, and its 36 odd levels are guarded as
in `paired_rims32`, then before its far hit a single one of 36 even levels
contains visits at both heights B and B+2. A possibly different even
level contains visits at both B+14 and B+16. This is a necessary local
obstruction, also conditional on `Control 32`, not width-16 closure.
With one additional outer guard level, `FourteenWindowInk` sharpens
each exact rim visit to a singleton white read that leaves a black mark
through the end of the observed passage.
`FourteenWindowRate` accumulates distinct rim marks over disjoint forward
windows. Under the aligned eventual width-16 and nonstandard hypotheses,
`tariff32` bounds a preceding high-water mark by `L+44+18·|ps|`,
strictly, when `ps` covers the black rim cells in the corresponding
range at the comparison endpoint. It does not assume monotone movement
or require the head to stay at that mark.

Run `bash check.sh "$prior_olean_paths"` with Lean 4.36.0 and the absolute
paths to the compiled span-14 driver and its prerequisites. The ten
modules and their recorded axiom reports are checked in a fresh directory.

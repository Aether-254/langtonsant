# A geometric reduction using a width-ten roster certificate

Every standard highway eventually fits a diagonal strip of width ten.
This statement is about any orbit with the standard read sequence,
not only one example, and permits rotation and arbitrary starting phase.

Conditional on a complete width-ten roster certificate, the general
highway conjecture is equivalent to the conjunction of two remaining
questions: (1) universal positive upper speed for finite-support initial
boards; (2) width-ten confinement, in either diagonal orientation,
of every finite-support translating tail. This reduction does not assert
such universal speed, confinement, or completion of the certificate.

The companion local-certification lemmas allow a chunk to check direct
local row links without computing access through the global table. It
suffices to prove that their target rows belong to the final roster.

Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-width-reduction/check.sh`.

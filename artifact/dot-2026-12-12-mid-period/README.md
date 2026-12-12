# Periods below the axial threshold: canonical certificate bridge

For a finite-support translating tail of positive period (P<148),
`shape_below_148` proves the following mutually exclusive arithmetic cases:

- The drift has signed component magnitudes (2,2), and (P) is divisible by four.
- The signed magnitudes are (3,1), (1,3), or (3,3); then (P) is one of
  126, 130, 134, 138, 142, 146.

These are necessary conditions, not existence claims. They use the checked
42-clock, the exclusion of unit diagonal drift, and the 148 axial bound.

`DiagonalCapture` lifts a span-at-most-13 theorem for canonical consistent
words of drift `(k,-k)` to a physical tail with arbitrary signs, for
(P>2k) and (k\geq0). The proof rotates the tail, finds a north-heading
phase, and applies the already verified strip classification. The analogous
normalization for oblique words reduces all signed shapes to (3,1) and
(3,-1), with no reflection required.

`period_below_of_certificates` assembles these bridges: assuming the two
diagonal span certificates and the oblique exclusion through a cutoff
(B\leq148), only standard period 104 remains below that cutoff. This
packet does not assert these additional certificates.

Replay with the compiled `Clock42Verified` and `ShortDrifts` modules
on the provided Lean path.

# Periodic translation in crossing-bounded periodic backgrounds

A repeated pair of finite passage signatures can force a translating
tail even when the two initial half-planes are not white: it suffices
that they agree after aligning the cuts.

For an east-escaping ant with a finite transverse alphabet, uniformly
bounded crossing counts, and a horizontally periodic right-hand
background, the exact passage theorem yields an **axial translating
tail**. Equality of the finite crossing signatures is sought at cuts
separated by multiples of the background period.

In particular an ant confined to any four adjacent rows on an initial
board that is horizontally periodic must eventually translate along
the rows in one of the two directions. No finite-support hypothesis
is imposed. This combines the earlier 21-crossing cap and one-ended
escape with the generalized passage proof; it does not assert that
an arbitrary orbit enters such a band.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `FinitePassage` and `StripFourEnd`.

The independent witness packet also shows why finite support matters.
A full infinite black row gives period four with horizontal
displacement two and confinement to two rows. The infinite checkerboard
gives period two with displacement (1,1). The latter is the smallest
positive translating period on arbitrary boards; the finite-support
lower bound 104 does not apply to either example.

# Finite rectangle trigger for standard southeast translation

The timed width-ten roster tracks concrete progress within a bounded
number of microsteps. Its fast references still refine the exact original
ant dynamics. A trajectory advancing far enough through a fresh
width-ten rectangle while staying within the restricted levels during the
observed prefix must reach the canonical seed by that observation.
No future strip hypothesis is required.

The parity-free span-eleven theorem uses columns X−1 through X+222,
an east side initially white on the relevant strip levels,
and a prefix ending at or beyond X+222. The span-twelve statement
with the additional vertical-rim condition is also checked. These
implications take a **timed roster** as a premise. They do not claim
that every trajectory enters such a rectangle.

`shifted_ten_seed` checks a second eastbound mask (relative height 4)
by 26-step replay to the ordinary canonical seed, independently of the
full roster. The original canonical seed then supplies the certified
standard phase alignment.

Verify using Lean 4.36.0:
`bash artifact/dot-2026-12-12-finite-rectangles/check.sh`.

TenWindow provides the converse (every standard finite-support tail
eventually presents such a finite fresh window after rotation) and a
sound and complete executable checker of a supplied observation window.
The resulting conjecture equivalence is conditional on the roster.

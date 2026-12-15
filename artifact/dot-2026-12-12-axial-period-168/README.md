# Axial translation periods below 168 are impossible

Import `AxialPeriod168` with Lean 4.36.0. A positive axial
translation period starting from a finite-support initial board
is at least 168. For displacement exactly two cells along an
axis, it is at least 172. Corresponding consistent-word bounds
require no separate finite-support assumption because the word
has a finite-board realization.

The earlier checked classification forces every axial candidate
below 168 to have two-cell displacement. The bottom-five and
top-four cut certificates exclude budgets 14 and 26; the
nine-cut ledger gives at least 168, and the two-cell mod-eight
restriction improves that particular bound to 172. Neither
bound asserts existence at its endpoint.

Run `bash check.sh "$PREREQUISITE_PATH"` with absolute paths to
the published cap-pair bridge and the compiled bottom-fourteen
and top-twenty-six certificates and their dependencies.

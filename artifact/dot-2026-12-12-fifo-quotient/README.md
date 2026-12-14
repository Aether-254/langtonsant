# Exact cyclic class and primitive decision

Use Lean 4.36.0. Pass `bash check.sh "$LEAN_PATH"` an absolute module
search path containing the already built `FoldPhase.olean` and its
transitive dependencies. The check compiles the two local modules in a
fresh directory, treats warnings as errors, and compares axiom reports.

Fix a successful `FreshPieces.Fold.test v P l` with `v=(m,d)`.
The list `orbit v P l` contains the signatures at column phases
0 through m−1.

* `orbit_iff_represents`: membership is equivalent to success plus
  matching the synthesized trajectory up to time and space shifts.
* `orbit_iff_cycle`: equivalently, a member passes the unrestricted
  test and its seed reads the same cyclic P-letter word. The drift
  is held fixed and the arithmetic traffic quota is not imposed.
* `orbit_nodup_iff`: all m entries are distinct precisely when the
  synthesized seed has no positive shorter translation, even after
  discarding more of its initial trajectory. Thus a primitive cyclic
  class has exactly m distinct unrestricted successful lists.
* `primitivePossible_iff`: for m > 0 the finite Boolean test
  `primitivePossible v P` decides whether some finite-support board
  has a translating tail with the given displacement and period
  and no positive shorter translation. This uses the previous
  accepted-list bound to choose a representative.

These are fixed-parameter equivalences. They do not assert that a
particular new period exists, or that exhaustive enumeration is fast.

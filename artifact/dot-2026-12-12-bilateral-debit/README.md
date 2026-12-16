# A necessary active-ink profile for a smallest failure

Work in `LangtonsAnt.Bilateral.Debit`. A forward-active black site of
s is a currently black p visited at some j ≥ 0 from s. In particular
the current square counts when black. The reverse path is not in
this definition. `Stock` lists these sites without repetition.

## Prefix identity

`Stock.path`, `Stock.finite` and `Stock.saturated` show that retaining
only the stock yields a finite state in the very same pose, with
the whole forward path and all its reads unchanged. This can be
applied at any suffix. It need not preserve earlier history.

Let D count black reads in the first n departures. Let C count
white reads there **only** when the same location is queried at
least once strictly later. That later visit can be after the window.
With A(t) the future-active black count at t, `Stock.balance` proves

    A(n) + D = A(0) + C.

Every black departure removes one active site; a white departure
creates one exactly when there is a later return. This statement
does not require a finite ambient board, just a finite starting stock.

## What would a smallest counterexample look like?

No counterexample is assumed to exist. If there is any finite-board
failure of the standard highway conjecture, minimize A(0) among
**all** such failures and poses. For any minimizer with value m:

* m > 0, the head reads white, and D ≤ C in **each** prefix.
  Equality is equivalent to being back at the same minimum at n.
  In any ordinary forward interval ending at a minimum, C ≤ D.
* `Low.choose` finds a time k ≤ 2 with the **same** minimum m where
  the current site has some strictly later visit. It also gives a
  finite, saturated replacement of this suffix with exactly m black
  sites, also a minimizer. If the first three departures were all
  without later visits the minimum would persist through move three;
  the required four white turns would complete a square. The
  statement needs one later visit, not infinitely many.
* For that replacement all black sites are eventually read, and the
  square immediately behind the initial heading is white as well.
  Every strict deletion of black sites gives an eventually standard
  state, even if the starting pose is chosen anew. More generally
  every state with smaller finite active stock is eventually
  standard, regardless of unused marks.

`reduction` packages this profile conditionally. `conjecture_iff`
states that settling the finite-board conjecture on this restricted
class suffices. Neither this nor the prefix inequality proves
eventual standardness, detects nonreturn from a finite tape, or
assumes that a nonstandard orbit has to be nontranslating.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`BilateralTrim`, `SingleFlipReduction` and their dependencies. Both
local modules are rebuilt and all 46 theorem axiom reports compared exactly.

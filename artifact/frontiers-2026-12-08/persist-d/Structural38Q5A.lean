/-
Structural38Q5.lean -- Front D R38: infinite parametric `q = 5` tight potential bound.

For every integer `a` with `10 < a` and `gcd(a, 5) = 1` (equivalently
`a % 10 ∈ {1, 2, 3, 4, 6, 7, 8, 9}`), the level walk with weights `(p, q) = (a, 5)`
and oblique drift `(5, -a)` has tight depth bound

    r = a % 10 = 1 :  H >= 2*a + 2
    r = a % 10 = 2 :  H >= 2*a + 4
    r = a % 10 = 3 :  H >= 2*a
    r = a % 10 = 4 :  H >= 2*a
    r = a % 10 = 6 :  H >= 2*a + 4
    r = a % 10 = 7 :  H >= 2*a + 3
    r = a % 10 = 8 :  H >= 2*a + 3
    r = a % 10 = 9 :  H >= 2*a + 3

The engine is the Round 33 generic potential lemma `no_drift_of_potential`.
The new content is an *infinite parametric* potential `phi5 a` on the reachable
state set at the boundary depth `H0 a` (per residue), proved to satisfy the
recurrence purely by `omega` -- no finite lookup table, no `decide` over a list,
no `native_decide`.

The potential is level-only: `phi5 a L d = (X5 a L, Y5 a L)` with
`a * X5 a L + 5 * Y5 a L = L - H0 a`.  `X5` depends only on `L % 5` (with a
single low/high split for `r ∈ {2, 4, 6, 8}`); `Y5` is then forced by the
divisibility relation and is defined by exact integer division.

Everything below is pure kernel: no `sorry`, no `axiom`, no `native_decide`,
no Mathlib.
-/

import Structural33Pot

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LangtonsAnt
namespace Structural38Q5

open Structural29 Structural30 Structural31 Structural32 Structural33Pot

/-! ## 1. Generic level-walk helpers -/

/-- Unit point displacement of one step in direction `d`. -/
def u38 (d : Direction) : Point :=
  match d with
  | .east => (1, 0) | .north => (0, 1) | .west => (-1, 0) | .south => (0, -1)

/-- Level change of one step in direction `d` for weights `(p, q)`. -/
def lamPQ (p q : Int) (d : Direction) : Int :=
  match d with
  | .east => p | .north => q | .west => -p | .south => -q

/-- Abstract successor in the level-walk graph for weights `(p, q)`. -/
def succPQ (p q : Int) (s : Int × Direction) (c : Bool) : Int × Direction :=
  (s.1 + lamPQ p q (turn c s.2), turn c s.2)

/-- The boundary depth for the `q = 5` family, periodic in `r = a % 10`. -/
def H0 (a : Int) : Int :=
  if a % 10 = 1 then 2 * a + 1
  else if a % 10 = 2 then 2 * a + 3
  else if a % 10 = 3 then 2 * a - 1
  else if a % 10 = 4 then 2 * a - 1
  else if a % 10 = 6 then 2 * a + 3
  else if a % 10 = 7 then 2 * a + 2
  else if a % 10 = 8 then 2 * a + 2
  else 2 * a + 2

/-- The `x`-coordinate of the `q = 5` potential, a function of `L % 5` (with a
single low/high split for `r ∈ {2, 4, 6, 8}`). -/
def X5 (a L : Int) : Int :=
  if a % 10 = 1 then
    if L % 5 = 0 then -3 else (if L % 5 = 1 then -2 else (if L % 5 = 2 then -1 else (if L % 5 = 3 then 0 else (if L % 5 = 4 then 1 else 0))))
  else if a % 10 = 2 then
    if L % 5 = 0 then -1 else (if L % 5 = 1 then (if L ≤ a - 1 then -3 else 2) else (if L % 5 = 2 then 0 else (if L % 5 = 3 then -2 else (if L % 5 = 4 then 1 else 0))))
  else if a % 10 = 3 then
    if L % 5 = 0 then 0 else (if L % 5 = 1 then 2 else (if L % 5 = 2 then -1 else (if L % 5 = 3 then 1 else (if L % 5 = 4 then 3 else 0))))
  else if a % 10 = 4 then
    if L % 5 = 0 then 2 else (if L % 5 = 1 then 1 else (if L % 5 = 2 then 0 else (if L % 5 = 3 then (if L ≤ a - 1 then -1 else 4) else (if L % 5 = 4 then 3 else 0))))
  else if a % 10 = 6 then
    if L % 5 = 0 then (if L ≤ a - 1 then -5 else 0) else (if L % 5 = 1 then -4 else (if L % 5 = 2 then -3 else (if L % 5 = 3 then -2 else (if L % 5 = 4 then -1 else 0))))
  else if a % 10 = 7 then
    if L % 5 = 0 then -3 else (if L % 5 = 1 then 0 else (if L % 5 = 2 then -2 else (if L % 5 = 3 then 1 else (if L % 5 = 4 then -1 else 0))))
  else if a % 10 = 8 then
    if L % 5 = 0 then -1 else (if L % 5 = 1 then 1 else (if L % 5 = 2 then (if L ≤ a - 1 then -2 else 3) else (if L % 5 = 3 then 0 else (if L % 5 = 4 then 2 else 0))))
  else if a % 10 = 9 then
    if L % 5 = 0 then 0 else (if L % 5 = 1 then -1 else (if L % 5 = 2 then -2 else (if L % 5 = 3 then 2 else (if L % 5 = 4 then 1 else 0))))
  else 0

/-- The `y`-coordinate, forced by `a * X5 + 5 * Y5 = L - H0 a`. -/
def Y5 (a L : Int) : Int := (L - H0 a - a * X5 a L) / 5

/-- The level-only potential. -/
def phi5 (a L : Int) (_d : Direction) : Point := (X5 a L, Y5 a L)


/-! ## 2. Reachable state predicates (per residue, per direction) -/

/-- `r = 1` (`a % 10 = 1`): reachable directions at boundary depth. -/
abbrev isE_r1 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ a ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 10 = 3 ∧ a + 2 ≤ L ∧ L ≤ 2 * a + 1) ∨
  (L % 10 = 7 ∧ a + 6 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 9 ∧ a + 8 ≤ L ∧ L ≤ 2 * a - 3)
abbrev isN_r1 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 10 ≤ L ∧ L ≤ a - 1) ∨
  (L % 10 = 2 ∧ 12 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 10 = 4 ∧ a + 13 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 4)
abbrev isW_r1 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ 1 ≤ L ∧ L ≤ a) ∨
  (L % 10 = 3 ∧ 3 ≤ L ∧ L ≤ a - 8) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 6) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 4)
abbrev isS_r1 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ a - 11) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ 2 * a - 10) ∨
  (L % 10 = 4 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 4)

/-- `r = 2` (`a % 10 = 2`): reachable directions at boundary depth. -/
abbrev isE_r2 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ a + 8 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 1 ∧ a + 9 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 3 ∧ a + 1 ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 10 = 4 ∧ a + 2 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 10 = 7 ∧ a + 5 ≤ L ∧ L ≤ 2 * a + 3)
abbrev isN_r2 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ 11 ≤ L ∧ L ≤ a - 1) ∨
  (L % 10 = 2 ∧ 12 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a + 1) ∨
  (L % 10 = 6 ∧ a + 14 ≤ L ∧ L ≤ 2 * a + 2) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 5)
abbrev isW_r2 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ a - 2) ∨
  (L % 10 = 3 ∧ 3 ≤ L ∧ L ≤ a + 1) ∨
  (L % 10 = 4 ∧ 4 ≤ L ∧ L ≤ a + 2) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ a - 6) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 5)
abbrev isS_r2 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ 1 ≤ L ∧ L ≤ a - 11) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 9) ∨
  (L % 10 = 6 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 5)

/-- `r = 3` (`a % 10 = 3`): reachable directions at boundary depth. -/
abbrev isE_r3 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ a + 8 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 3 ∧ a ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 5 ∧ a + 2 ≤ L ∧ L ≤ 2 * a - 1)
abbrev isN_r3 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 10 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 2 ∧ 12 ≤ L ∧ L ≤ a - 1) ∨
  (L % 10 = 6 ∧ a + 13 ≤ L ∧ L ≤ 2 * a - 10) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 8)
abbrev isW_r3 (a L : Int) : Prop :=
  (L % 10 = 3 ∧ 3 ≤ L ∧ L ≤ a - 10) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 8) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 6)
abbrev isS_r3 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ a - 11) ∨
  (L % 10 = 6 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 10) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 8)

/-- `r = 4` (`a % 10 = 4`): reachable directions at boundary depth. -/
abbrev isE_r4 (a L : Int) : Prop :=
  (L % 10 = 3 ∧ a + 9 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 4 ∧ a ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 5 ∧ a + 1 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 6 ∧ a + 2 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 7 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 1)
abbrev isN_r4 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 10 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 10 = 1 ∧ 11 ≤ L ∧ L ≤ 2 * a - 7) ∨
  (L % 10 = 2 ∧ 12 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 3 ∧ 13 ≤ L ∧ L ≤ a - 1) ∨
  (L % 10 = 8 ∧ a + 14 ≤ L ∧ L ≤ 2 * a - 10) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 9)
abbrev isW_r4 (a L : Int) : Prop :=
  (L % 10 = 4 ∧ 4 ≤ L ∧ L ≤ a - 10) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 9) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ a - 8) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 7) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ a - 6)
abbrev isS_r4 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ 2 * a - 8) ∨
  (L % 10 = 1 ∧ 1 ≤ L ∧ L ≤ 2 * a - 7) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 3 ∧ 3 ≤ L ∧ L ≤ a - 11) ∨
  (L % 10 = 8 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 10) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 9)

/-- `r = 6` (`a % 10 = 6`): reachable directions at boundary depth. -/
abbrev isE_r6 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ a + 5 ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 10 = 2 ∧ a + 6 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 10 = 3 ∧ a + 7 ≤ L ∧ L ≤ 2 * a + 1) ∨
  (L % 10 = 4 ∧ a + 8 ≤ L ∧ L ≤ 2 * a + 2) ∨
  (L % 10 = 5 ∧ a + 9 ≤ L ∧ L ≤ 2 * a + 3)
abbrev isN_r6 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ a + 14 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 1) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 3)
abbrev isW_r6 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ a - 6) ∨
  (L % 10 = 1 ∧ 1 ≤ L ∧ L ≤ a - 5) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ a - 4) ∨
  (L % 10 = 3 ∧ 3 ≤ L ∧ L ≤ a - 3) ∨
  (L % 10 = 4 ∧ 4 ≤ L ∧ L ≤ a - 2)
abbrev isS_r6 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 11) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 3)

/-- `r = 7` (`a % 10 = 7`): reachable directions at boundary depth. -/
abbrev isE_r7 (a L : Int) : Prop :=
  (L % 10 = 2 ∧ a + 5 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 4 ∧ a + 7 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 10 = 6 ∧ a + 9 ≤ L ∧ L ≤ 2 * a + 2)
abbrev isN_r7 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ a + 14 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 2) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 7) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 5)
abbrev isW_r7 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ a - 7) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ a - 5) ∨
  (L % 10 = 4 ∧ 4 ≤ L ∧ L ≤ a - 3)
abbrev isS_r7 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 12) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ 2 * a - 7) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 5)

/-- `r = 8` (`a % 10 = 8`): reachable directions at boundary depth. -/
abbrev isE_r8 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ a + 3 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 4 ∧ a + 6 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 5 ∧ a + 7 ≤ L ∧ L ≤ 2 * a - 1) ∨
  (L % 10 = 7 ∧ a + 9 ≤ L ∧ L ≤ 2 * a + 1) ∨
  (L % 10 = 8 ∧ a ≤ L ∧ L ≤ 2 * a + 2)
abbrev isN_r8 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 10 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 2 ∧ a + 14 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 3 ∧ 13 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 1) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 7)
abbrev isW_r8 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ 1 ≤ L ∧ L ≤ a - 7) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ a - 6) ∨
  (L % 10 = 4 ∧ 4 ≤ L ∧ L ≤ a - 4) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ a - 3) ∨
  (L % 10 = 8 ∧ 8 ≤ L ∧ L ≤ a)
abbrev isS_r8 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ 2 * a - 6) ∨
  (L % 10 = 2 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 3 ∧ 3 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ 2 * a - 10) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 11) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 7)

/-- `r = 9` (`a % 10 = 9`): reachable directions at boundary depth. -/
abbrev isE_r9 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ a + 1 ≤ L ∧ L ≤ 2 * a + 2) ∨
  (L % 10 = 4 ∧ a + 5 ≤ L ∧ L ≤ 2 * a - 4) ∨
  (L % 10 = 6 ∧ a + 7 ≤ L ∧ L ≤ 2 * a - 2) ∨
  (L % 10 = 8 ∧ a + 9 ≤ L ∧ L ≤ 2 * a)
abbrev isN_r9 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ 11 ≤ L ∧ L ≤ 2 * a - 7) ∨
  (L % 10 = 3 ∧ a + 14 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 2) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a + 1)
abbrev isW_r9 (a L : Int) : Prop :=
  (L % 10 = 0 ∧ 0 ≤ L ∧ L ≤ a + 1) ∨
  (L % 10 = 2 ∧ 2 ≤ L ∧ L ≤ a - 7) ∨
  (L % 10 = 4 ∧ 4 ≤ L ∧ L ≤ a - 5) ∨
  (L % 10 = 6 ∧ 6 ≤ L ∧ L ≤ a - 3)
abbrev isS_r9 (a L : Int) : Prop :=
  (L % 10 = 1 ∧ 1 ≤ L ∧ L ≤ 2 * a - 7) ∨
  (L % 10 = 3 ∧ a + 4 ≤ L ∧ L ≤ 2 * a - 5) ∨
  (L % 10 = 5 ∧ 5 ≤ L ∧ L ≤ 2 * a - 3) ∨
  (L % 10 = 7 ∧ 7 ≤ L ∧ L ≤ a - 12) ∨
  (L % 10 = 9 ∧ 9 ≤ L ∧ L ≤ 2 * a - 9)

/-- The reachable state set of the `q = 5` level walk at depth `H0 a`. -/
def S38 (a : Int) (s : Int × Direction) : Prop :=
  if a % 10 = 1 then
    match s.2 with
    | .east => isE_r1 a s.1
    | .north => isN_r1 a s.1
    | .west => isW_r1 a s.1
    | .south => isS_r1 a s.1
  else if a % 10 = 2 then
    match s.2 with
    | .east => isE_r2 a s.1
    | .north => isN_r2 a s.1
    | .west => isW_r2 a s.1
    | .south => isS_r2 a s.1
  else if a % 10 = 3 then
    match s.2 with
    | .east => isE_r3 a s.1
    | .north => isN_r3 a s.1
    | .west => isW_r3 a s.1
    | .south => isS_r3 a s.1
  else if a % 10 = 4 then
    match s.2 with
    | .east => isE_r4 a s.1
    | .north => isN_r4 a s.1
    | .west => isW_r4 a s.1
    | .south => isS_r4 a s.1
  else if a % 10 = 6 then
    match s.2 with
    | .east => isE_r6 a s.1
    | .north => isN_r6 a s.1
    | .west => isW_r6 a s.1
    | .south => isS_r6 a s.1
  else if a % 10 = 7 then
    match s.2 with
    | .east => isE_r7 a s.1
    | .north => isN_r7 a s.1
    | .west => isW_r7 a s.1
    | .south => isS_r7 a s.1
  else if a % 10 = 8 then
    match s.2 with
    | .east => isE_r8 a s.1
    | .north => isN_r8 a s.1
    | .west => isW_r8 a s.1
    | .south => isS_r8 a s.1
  else if a % 10 = 9 then
    match s.2 with
    | .east => isE_r9 a s.1
    | .north => isN_r9 a s.1
    | .west => isW_r9 a s.1
    | .south => isS_r9 a s.1
  else False

/-! ## 3. Simplification lemmas for `H0` and `X5` -/
theorem H0_r1 (a : Int) (ha : a % 10 = 1) : H0 a = 2 * a + 1 := by simp [H0, ha]
theorem H0_r2 (a : Int) (ha : a % 10 = 2) : H0 a = 2 * a + 3 := by simp [H0, ha]
theorem H0_r3 (a : Int) (ha : a % 10 = 3) : H0 a = 2 * a - 1 := by simp [H0, ha]
theorem H0_r4 (a : Int) (ha : a % 10 = 4) : H0 a = 2 * a - 1 := by simp [H0, ha]
theorem H0_r6 (a : Int) (ha : a % 10 = 6) : H0 a = 2 * a + 3 := by simp [H0, ha]
theorem H0_r7 (a : Int) (ha : a % 10 = 7) : H0 a = 2 * a + 2 := by simp [H0, ha]
theorem H0_r8 (a : Int) (ha : a % 10 = 8) : H0 a = 2 * a + 2 := by simp [H0, ha]
theorem H0_r9 (a : Int) (ha : a % 10 = 9) : H0 a = 2 * a + 2 := by simp [H0, ha]

theorem X5_r1_of0 (a L : Int) (ha : a % 10 = 1) (h : L % 5 = 0) : X5 a L = -3 := by
  simp [X5, ha, h]
theorem X5_r1_of1 (a L : Int) (ha : a % 10 = 1) (h : L % 5 = 1) : X5 a L = -2 := by
  simp [X5, ha, h]
theorem X5_r1_of2 (a L : Int) (ha : a % 10 = 1) (h : L % 5 = 2) : X5 a L = -1 := by
  simp [X5, ha, h]
theorem X5_r1_of3 (a L : Int) (ha : a % 10 = 1) (h : L % 5 = 3) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r1_of4 (a L : Int) (ha : a % 10 = 1) (h : L % 5 = 4) : X5 a L = 1 := by
  simp [X5, ha, h]

theorem X5_r2_of0 (a L : Int) (ha : a % 10 = 2) (h : L % 5 = 0) : X5 a L = -1 := by
  simp [X5, ha, h]
theorem X5_r2_of1_low (a L : Int) (ha : a % 10 = 2) (h : L % 5 = 1) (hl : L ≤ a - 1) :
    X5 a L = -3 := by
  simp [X5, ha, h, hl]
theorem X5_r2_of1_high (a L : Int) (ha : a % 10 = 2) (h : L % 5 = 1) (hl : a ≤ L) :
    X5 a L = 2 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X5, ha, h, hnot]
theorem X5_r2_of2 (a L : Int) (ha : a % 10 = 2) (h : L % 5 = 2) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r2_of3 (a L : Int) (ha : a % 10 = 2) (h : L % 5 = 3) : X5 a L = -2 := by
  simp [X5, ha, h]
theorem X5_r2_of4 (a L : Int) (ha : a % 10 = 2) (h : L % 5 = 4) : X5 a L = 1 := by
  simp [X5, ha, h]

theorem X5_r3_of0 (a L : Int) (ha : a % 10 = 3) (h : L % 5 = 0) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r3_of1 (a L : Int) (ha : a % 10 = 3) (h : L % 5 = 1) : X5 a L = 2 := by
  simp [X5, ha, h]
theorem X5_r3_of2 (a L : Int) (ha : a % 10 = 3) (h : L % 5 = 2) : X5 a L = -1 := by
  simp [X5, ha, h]
theorem X5_r3_of3 (a L : Int) (ha : a % 10 = 3) (h : L % 5 = 3) : X5 a L = 1 := by
  simp [X5, ha, h]
theorem X5_r3_of4 (a L : Int) (ha : a % 10 = 3) (h : L % 5 = 4) : X5 a L = 3 := by
  simp [X5, ha, h]

theorem X5_r4_of0 (a L : Int) (ha : a % 10 = 4) (h : L % 5 = 0) : X5 a L = 2 := by
  simp [X5, ha, h]
theorem X5_r4_of1 (a L : Int) (ha : a % 10 = 4) (h : L % 5 = 1) : X5 a L = 1 := by
  simp [X5, ha, h]
theorem X5_r4_of2 (a L : Int) (ha : a % 10 = 4) (h : L % 5 = 2) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r4_of3_low (a L : Int) (ha : a % 10 = 4) (h : L % 5 = 3) (hl : L ≤ a - 1) :
    X5 a L = -1 := by
  simp [X5, ha, h, hl]
theorem X5_r4_of3_high (a L : Int) (ha : a % 10 = 4) (h : L % 5 = 3) (hl : a ≤ L) :
    X5 a L = 4 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X5, ha, h, hnot]
theorem X5_r4_of4 (a L : Int) (ha : a % 10 = 4) (h : L % 5 = 4) : X5 a L = 3 := by
  simp [X5, ha, h]

theorem X5_r6_of0_low (a L : Int) (ha : a % 10 = 6) (h : L % 5 = 0) (hl : L ≤ a - 1) :
    X5 a L = -5 := by
  simp [X5, ha, h, hl]
theorem X5_r6_of0_high (a L : Int) (ha : a % 10 = 6) (h : L % 5 = 0) (hl : a ≤ L) :
    X5 a L = 0 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X5, ha, h, hnot]
theorem X5_r6_of1 (a L : Int) (ha : a % 10 = 6) (h : L % 5 = 1) : X5 a L = -4 := by
  simp [X5, ha, h]
theorem X5_r6_of2 (a L : Int) (ha : a % 10 = 6) (h : L % 5 = 2) : X5 a L = -3 := by
  simp [X5, ha, h]
theorem X5_r6_of3 (a L : Int) (ha : a % 10 = 6) (h : L % 5 = 3) : X5 a L = -2 := by
  simp [X5, ha, h]
theorem X5_r6_of4 (a L : Int) (ha : a % 10 = 6) (h : L % 5 = 4) : X5 a L = -1 := by
  simp [X5, ha, h]

theorem X5_r7_of0 (a L : Int) (ha : a % 10 = 7) (h : L % 5 = 0) : X5 a L = -3 := by
  simp [X5, ha, h]
theorem X5_r7_of1 (a L : Int) (ha : a % 10 = 7) (h : L % 5 = 1) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r7_of2 (a L : Int) (ha : a % 10 = 7) (h : L % 5 = 2) : X5 a L = -2 := by
  simp [X5, ha, h]
theorem X5_r7_of3 (a L : Int) (ha : a % 10 = 7) (h : L % 5 = 3) : X5 a L = 1 := by
  simp [X5, ha, h]
theorem X5_r7_of4 (a L : Int) (ha : a % 10 = 7) (h : L % 5 = 4) : X5 a L = -1 := by
  simp [X5, ha, h]

theorem X5_r8_of0 (a L : Int) (ha : a % 10 = 8) (h : L % 5 = 0) : X5 a L = -1 := by
  simp [X5, ha, h]
theorem X5_r8_of1 (a L : Int) (ha : a % 10 = 8) (h : L % 5 = 1) : X5 a L = 1 := by
  simp [X5, ha, h]
theorem X5_r8_of2_low (a L : Int) (ha : a % 10 = 8) (h : L % 5 = 2) (hl : L ≤ a - 1) :
    X5 a L = -2 := by
  simp [X5, ha, h, hl]
theorem X5_r8_of2_high (a L : Int) (ha : a % 10 = 8) (h : L % 5 = 2) (hl : a ≤ L) :
    X5 a L = 3 := by
  have hnot : ¬ L ≤ a - 1 := by omega
  simp [X5, ha, h, hnot]
theorem X5_r8_of3 (a L : Int) (ha : a % 10 = 8) (h : L % 5 = 3) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r8_of4 (a L : Int) (ha : a % 10 = 8) (h : L % 5 = 4) : X5 a L = 2 := by
  simp [X5, ha, h]

theorem X5_r9_of0 (a L : Int) (ha : a % 10 = 9) (h : L % 5 = 0) : X5 a L = 0 := by
  simp [X5, ha, h]
theorem X5_r9_of1 (a L : Int) (ha : a % 10 = 9) (h : L % 5 = 1) : X5 a L = -1 := by
  simp [X5, ha, h]
theorem X5_r9_of2 (a L : Int) (ha : a % 10 = 9) (h : L % 5 = 2) : X5 a L = -2 := by
  simp [X5, ha, h]
theorem X5_r9_of3 (a L : Int) (ha : a % 10 = 9) (h : L % 5 = 3) : X5 a L = 2 := by
  simp [X5, ha, h]
theorem X5_r9_of4 (a L : Int) (ha : a % 10 = 9) (h : L % 5 = 4) : X5 a L = 1 := by
  simp [X5, ha, h]

/-! ## 4. The divisibility relation `5 * Y5 = L - H0 - a * X5` -/
theorem Y5_mul5_r1 (a L : Int) (ha : a % 10 = 1) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 1 := by omega
  have hd : (L - (2 * a + 1) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = -3 := X5_r1_of0 a L ha h0
      rw [hX]
      omega
    · have hX : X5 a L = -2 := X5_r1_of1 a L ha h1
      rw [hX]
      omega
    · have hX : X5 a L = -1 := X5_r1_of2 a L ha h2
      rw [hX]
      omega
    · have hX : X5 a L = 0 := X5_r1_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r1_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a + 1) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 1) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r2 (a L : Int) (ha : a % 10 = 2) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 2 := by omega
  have hd : (L - (2 * a + 3) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = -1 := X5_r2_of0 a L ha h0
      rw [hX]
      omega
    · by_cases hle : L ≤ a - 1
      · have hX : X5 a L = -3 := X5_r2_of1_low a L ha h1 hle
        rw [hX]
        omega
      · have hge : a ≤ L := by omega
        have hX : X5 a L = 2 := X5_r2_of1_high a L ha h1 hge
        rw [hX]
        omega
    · have hX : X5 a L = 0 := X5_r2_of2 a L ha h2
      rw [hX]
      omega
    · have hX : X5 a L = -2 := X5_r2_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r2_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a + 3) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 3) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r3 (a L : Int) (ha : a % 10 = 3) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 3 := by omega
  have hd : (L - (2 * a - 1) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = 0 := X5_r3_of0 a L ha h0
      rw [hX]
      omega
    · have hX : X5 a L = 2 := X5_r3_of1 a L ha h1
      rw [hX]
      omega
    · have hX : X5 a L = -1 := X5_r3_of2 a L ha h2
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r3_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = 3 := X5_r3_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a - 1) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a - 1) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r4 (a L : Int) (ha : a % 10 = 4) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 4 := by omega
  have hd : (L - (2 * a - 1) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = 2 := X5_r4_of0 a L ha h0
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r4_of1 a L ha h1
      rw [hX]
      omega
    · have hX : X5 a L = 0 := X5_r4_of2 a L ha h2
      rw [hX]
      omega
    · by_cases hle : L ≤ a - 1
      · have hX : X5 a L = -1 := X5_r4_of3_low a L ha h3 hle
        rw [hX]
        omega
      · have hge : a ≤ L := by omega
        have hX : X5 a L = 4 := X5_r4_of3_high a L ha h3 hge
        rw [hX]
        omega
    · have hX : X5 a L = 3 := X5_r4_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a - 1) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a - 1) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r6 (a L : Int) (ha : a % 10 = 6) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 1 := by omega
  have hd : (L - (2 * a + 3) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · by_cases hle : L ≤ a - 1
      · have hX : X5 a L = -5 := X5_r6_of0_low a L ha h0 hle
        rw [hX]
        omega
      · have hge : a ≤ L := by omega
        have hX : X5 a L = 0 := X5_r6_of0_high a L ha h0 hge
        rw [hX]
        omega
    · have hX : X5 a L = -4 := X5_r6_of1 a L ha h1
      rw [hX]
      omega
    · have hX : X5 a L = -3 := X5_r6_of2 a L ha h2
      rw [hX]
      omega
    · have hX : X5 a L = -2 := X5_r6_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = -1 := X5_r6_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a + 3) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 3) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r7 (a L : Int) (ha : a % 10 = 7) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 2 := by omega
  have hd : (L - (2 * a + 2) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = -3 := X5_r7_of0 a L ha h0
      rw [hX]
      omega
    · have hX : X5 a L = 0 := X5_r7_of1 a L ha h1
      rw [hX]
      omega
    · have hX : X5 a L = -2 := X5_r7_of2 a L ha h2
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r7_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = -1 := X5_r7_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a + 2) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 2) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r8 (a L : Int) (ha : a % 10 = 8) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 3 := by omega
  have hd : (L - (2 * a + 2) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = -1 := X5_r8_of0 a L ha h0
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r8_of1 a L ha h1
      rw [hX]
      omega
    · by_cases hle : L ≤ a - 1
      · have hX : X5 a L = -2 := X5_r8_of2_low a L ha h2 hle
        rw [hX]
        omega
      · have hge : a ≤ L := by omega
        have hX : X5 a L = 3 := X5_r8_of2_high a L ha h2 hge
        rw [hX]
        omega
    · have hX : X5 a L = 0 := X5_r8_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = 2 := X5_r8_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a + 2) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 2) - a * X5 a L) hd'
  omega

theorem Y5_mul5_r9 (a L : Int) (ha : a % 10 = 9) : 5 * Y5 a L = L - H0 a - a * X5 a L := by
  unfold Y5
  have hH : H0 a = 2 * a + 2 := by simp [H0, ha]
  rw [hH]
  have ha5 : a % 5 = 4 := by omega
  have hd : (L - (2 * a + 2) - a * X5 a L) % 5 = 0 := by
    have hL : L % 5 = 0 ∨ L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    rcases hL with h0 | h1 | h2 | h3 | h4
    · have hX : X5 a L = 0 := X5_r9_of0 a L ha h0
      rw [hX]
      omega
    · have hX : X5 a L = -1 := X5_r9_of1 a L ha h1
      rw [hX]
      omega
    · have hX : X5 a L = -2 := X5_r9_of2 a L ha h2
      rw [hX]
      omega
    · have hX : X5 a L = 2 := X5_r9_of3 a L ha h3
      rw [hX]
      omega
    · have hX : X5 a L = 1 := X5_r9_of4 a L ha h4
      rw [hX]
      omega
  have hd' : 5 ∣ (L - (2 * a + 2) - a * X5 a L) := (Int.dvd_iff_emod_eq_zero).2 hd
  have h' := Int.ediv_mul_cancel (a := L - (2 * a + 2) - a * X5 a L) hd'
  omega

/-! ## Transition lemmas for `r = 1` (`a % 10 = 1`) -/

theorem trans_E_white_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isE_r1 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r1 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r1_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r1_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r1_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r1_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r1_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isE_r1 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r1 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r1_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r1_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r1_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r1_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r1_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isN_r1 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r1 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r1_of0 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r1_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r1_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r1_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + a) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r1_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isN_r1 a L)
    (hleg : 0 ≤ L - a) :
    isW_r1 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r1_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r1_of4 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r1_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r1_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r1_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isW_r1 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r1 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r1_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r1_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r1_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = -3 := X5_r1_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r1_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isW_r1 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r1 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r1_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r1_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r1_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = -3 := X5_r1_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r1_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - 5) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isS_r1 a L)
    (hleg : 0 ≤ L - a) :
    isW_r1 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r1_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r1_of4 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r1_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r1_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r1_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L - a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r1 {a L : Int} (ha : a % 10 = 1) (ha10 : 10 < a) (hs : isS_r1 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r1 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -3 := X5_r1_of0 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r1_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r1_of2 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r1_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -2 := X5_r1_of1 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r1_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + a) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 0 := X5_r1_of3 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r1_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r1 a (L + a) ha
        have hy := Y5_mul5_r1 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 2` (`a % 10 = 2`) -/

theorem trans_E_white_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isE_r2 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r2 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r2_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 2 := X5_r2_of1_high a L ha h5s hls
      have h5t : (L - 5) % 5 = 1 := by omega
      have hlt : a ≤ (L - 5) := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r2_of1_high a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r2_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r2_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r2_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isE_r2 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r2 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r2_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 2 := X5_r2_of1_high a L ha h5s hls
      have h5t : (L + 5) % 5 = 1 := by omega
      have hlt : a ≤ (L + 5) := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r2_of1_high a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r2_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r2_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r2_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isN_r2 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r2 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -3 := X5_r2_of1_low a L ha h5s hls
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r2_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r2_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r2_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r2_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 2 := X5_r2_of1_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isN_r2 a L)
    (hleg : 0 ≤ L - a) :
    isW_r2 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r2_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r2_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 2 := X5_r2_of1_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r2_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r2_of1_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r2_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isW_r2 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r2 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r2_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r2_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r2_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -3 := X5_r2_of1_low a L ha h5s hls
      have h5t : (L + 5) % 5 = 1 := by omega
      have hlt : (L + 5) ≤ a - 1 := by omega
      have hXt : X5 a (L + 5) = -3 := X5_r2_of1_low a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r2_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isW_r2 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r2 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r2_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r2_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r2_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -3 := X5_r2_of1_low a L ha h5s hls
      have h5t : (L - 5) % 5 = 1 := by omega
      have hlt : (L - 5) ≤ a - 1 := by omega
      have hXt : X5 a (L - 5) = -3 := X5_r2_of1_low a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r2_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - 5) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isS_r2 a L)
    (hleg : 0 ≤ L - a) :
    isW_r2 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r2_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r2_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 2 := X5_r2_of1_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r2_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r2_of1_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r2_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L - a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r2 {a L : Int} (ha : a % 10 = 2) (ha10 : 10 < a) (hs : isS_r2 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r2 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -3 := X5_r2_of1_low a L ha h5s hls
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r2_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r2_of2 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r2_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = -1 := X5_r2_of0 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r2_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r2_of3 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r2_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 1 := X5_r2_of4 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 2 := X5_r2_of1_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r2 a (L + a) ha
        have hy := Y5_mul5_r2 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 3` (`a % 10 = 3`) -/

theorem trans_E_white_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isE_r3 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r3 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 2 := X5_r3_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r3_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r3_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r3_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isE_r3 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r3 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 2 := X5_r3_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r3_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r3_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r3_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isN_r3 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r3 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r3_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r3_of2 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r3_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r3_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isN_r3 a L)
    (hleg : 0 ≤ L - a) :
    isW_r3 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r3_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 2 := X5_r3_of1 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r3_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r3_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isW_r3 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r3 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r3_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r3_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r3_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r3_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isW_r3 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r3 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r3_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r3_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r3_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r3_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - 5) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isS_r3 a L)
    (hleg : 0 ≤ L - a) :
    isW_r3 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r3_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 2 := X5_r3_of1 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r3_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r3_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L - a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r3 {a L : Int} (ha : a % 10 = 3) (ha10 : 10 < a) (hs : isS_r3 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r3 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 0 := X5_r3_of0 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r3_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -1 := X5_r3_of2 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r3_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = 1 := X5_r3_of3 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r3_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r3 a (L + a) ha
        have hy := Y5_mul5_r3 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 4` (`a % 10 = 4`) -/

theorem trans_E_white_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isE_r4 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r4 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 4 := X5_r4_of3_high a L ha h5s hls
      have h5t : (L - 5) % 5 = 3 := by omega
      have hlt : a ≤ (L - 5) := by omega
      have hXt : X5 a (L - 5) = 4 := X5_r4_of3_high a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 3 := X5_r4_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r4_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r4_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r4_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isE_r4 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r4 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 4 := X5_r4_of3_high a L ha h5s hls
      have h5t : (L + 5) % 5 = 3 := by omega
      have hlt : a ≤ (L + 5) := by omega
      have hXt : X5 a (L + 5) = 4 := X5_r4_of3_high a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 3 := X5_r4_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r4_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r4_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r4_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isN_r4 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r4 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 3 := X5_r4_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r4_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r4_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -1 := X5_r4_of3_low a L ha h5s hls
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r4_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 4 := X5_r4_of3_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isN_r4 a L)
    (hleg : 0 ≤ L - a) :
    isW_r4 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r4_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r4_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r4_of3_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 4 := X5_r4_of3_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 3 := X5_r4_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = 2 := X5_r4_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isW_r4 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r4 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = 3 := X5_r4_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L + 5) % 5 = 0 := by omega
      have hXt : X5 a (L + 5) = 2 := X5_r4_of0 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = 1 := X5_r4_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r4_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -1 := X5_r4_of3_low a L ha h5s hls
      have h5t : (L + 5) % 5 = 3 := by omega
      have hlt : (L + 5) ≤ a - 1 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r4_of3_low a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isW_r4 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r4 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = 3 := X5_r4_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L - 5) % 5 = 0 := by omega
      have hXt : X5 a (L - 5) = 2 := X5_r4_of0 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = 1 := X5_r4_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r4_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -1 := X5_r4_of3_low a L ha h5s hls
      have h5t : (L - 5) % 5 = 3 := by omega
      have hlt : (L - 5) ≤ a - 1 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r4_of3_low a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - 5) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isS_r4 a L)
    (hleg : 0 ≤ L - a) :
    isW_r4 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = 1 := X5_r4_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = 0 := X5_r4_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r4_of3_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 4 := X5_r4_of3_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = 3 := X5_r4_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hXt : X5 a (L - a) = 2 := X5_r4_of0 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L - a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r4 {a L : Int} (ha : a % 10 = 4) (ha10 : 10 < a) (hs : isS_r4 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r4 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a - 1 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hXs : X5 a L = 2 := X5_r4_of0 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = 3 := X5_r4_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = 1 := X5_r4_of1 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hXt : X5 a (L + a) = 2 := X5_r4_of0 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = 0 := X5_r4_of2 a L ha h5s
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = 1 := X5_r4_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -1 := X5_r4_of3_low a L ha h5s hls
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = 0 := X5_r4_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = 3 := X5_r4_of4 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 4 := X5_r4_of3_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r4 a (L + a) ha
        have hy := Y5_mul5_r4 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Transition lemmas for `r = 6` (`a % 10 = 6`) -/

theorem trans_E_white_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isE_r6 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r6 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .east) (0, -1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = -4 := X5_r6_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -3 := X5_r6_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r6_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r6_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L - 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 0 := X5_r6_of0_high a L ha h5s hls
      have h5t : (L - 5) % 5 = 0 := by omega
      have hlt : a ≤ (L - 5) := by omega
      have hXt : X5 a (L - 5) = 0 := X5_r6_of0_high a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_E_black_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isE_r6 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r6 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .east) (0, 1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = -4 := X5_r6_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -3 := X5_r6_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r6_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r6_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · left
      have h10t : (L + 5) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 0 := X5_r6_of0_high a L ha h5s hls
      have h5t : (L + 5) % 5 = 0 := by omega
      have hlt : a ≤ (L + 5) := by omega
      have hXt : X5 a (L + 5) = 0 := X5_r6_of0_high a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_N_white_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isN_r6 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r6 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .north) (1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -5 := X5_r6_of0_low a L ha h5s hls
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = -4 := X5_r6_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = -3 := X5_r6_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r6_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r6_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 0 := X5_r6_of0_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_N_black_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isN_r6 a L)
    (hleg : 0 ≤ L - a) :
    isW_r6 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .north) (-1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 0 := X5_r6_of0_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r6_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -5 := X5_r6_of0_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = -4 := X5_r6_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r6_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r6_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_W_white_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isW_r6 a L)
    (hleg : L + 5 ≤ H0 a) :
    isN_r6 a ((L + 5)) ∧ phi5 a ((L + 5)) .north = addPoint (phi5 a L .west) (0, 1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L + 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -5 := X5_r6_of0_low a L ha h5s hls
      have h5t : (L + 5) % 5 = 0 := by omega
      have hlt : (L + 5) ≤ a - 1 := by omega
      have hXt : X5 a (L + 5) = -5 := X5_r6_of0_low a (L + 5) ha h5t hlt
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L + 5) % 5 = 1 := by omega
      have hXt : X5 a (L + 5) = -4 := X5_r6_of1 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L + 5) % 5 = 2 := by omega
      have hXt : X5 a (L + 5) = -3 := X5_r6_of2 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L + 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L + 5) % 5 = 3 := by omega
      have hXt : X5 a (L + 5) = -2 := X5_r6_of3 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L + 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L + 5) % 5 = 4 := by omega
      have hXt : X5 a (L + 5) = -1 := X5_r6_of4 a (L + 5) ha h5t
      have hX : X5 a (L + 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + 5) - (Y5 a L + 1)) = 0 := by omega
        have hz : Y5 a (L + 5) - (Y5 a L + 1) = 0 := by omega
        omega

theorem trans_W_black_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isW_r6 a L)
    (hleg : 0 ≤ L - 5) :
    isS_r6 a ((L - 5)) ∧ phi5 a ((L - 5)) .south = addPoint (phi5 a L .west) (0, -1) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; left
      have h10t : (L - 5) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -5 := X5_r6_of0_low a L ha h5s hls
      have h5t : (L - 5) % 5 = 0 := by omega
      have hlt : (L - 5) ≤ a - 1 := by omega
      have hXt : X5 a (L - 5) = -5 := X5_r6_of0_low a (L - 5) ha h5t hlt
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - 5) % 10 = 6 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L - 5) % 5 = 1 := by omega
      have hXt : X5 a (L - 5) = -4 := X5_r6_of1 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - 5) % 10 = 7 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L - 5) % 5 = 2 := by omega
      have hXt : X5 a (L - 5) = -3 := X5_r6_of2 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; left
      have h10t : (L - 5) % 10 = 8 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L - 5) % 5 = 3 := by omega
      have hXt : X5 a (L - 5) = -2 := X5_r6_of3 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right; right
      have h10t : (L - 5) % 10 = 9 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L - 5) % 5 = 4 := by omega
      have hXt : X5 a (L - 5) = -1 := X5_r6_of4 a (L - 5) ha h5t
      have hX : X5 a (L - 5) = X5 a L + 0 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - 5) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - 5) - (Y5 a L + -1)) = 0 := by omega
        have hz : Y5 a (L - 5) - (Y5 a L + -1) = 0 := by omega
        omega

theorem trans_S_white_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isS_r6 a L)
    (hleg : 0 ≤ L - a) :
    isW_r6 a ((L - a)) ∧ phi5 a ((L - a)) .west = addPoint (phi5 a L .south) (-1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    constructor
    · right; right; right; right
      have h10t : (L - a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : a ≤ L := by omega
      have hXs : X5 a L = 0 := X5_r6_of0_high a L ha h5s hls
      have h5t : (L - a) % 5 = 4 := by omega
      have hXt : X5 a (L - a) = -1 := X5_r6_of4 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    exfalso
    have hlt : (L - a) < 0 := by omega
    omega
  · 
    constructor
    · left
      have h10t : (L - a) % 10 = 0 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L - a) % 5 = 0 := by omega
      have hlt : (L - a) ≤ a - 1 := by omega
      have hXt : X5 a (L - a) = -5 := X5_r6_of0_low a (L - a) ha h5t hlt
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L - a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L - a) % 5 = 1 := by omega
      have hXt : X5 a (L - a) = -4 := X5_r6_of1 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L - a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L - a) % 5 = 2 := by omega
      have hXt : X5 a (L - a) = -3 := X5_r6_of2 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L - a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L - a) % 5 = 3 := by omega
      have hXt : X5 a (L - a) = -2 := X5_r6_of3 a (L - a) ha h5t
      have hX : X5 a (L - a) = X5 a L + -1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L - a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L - a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L - a) - (Y5 a L + 0) = 0 := by omega
        omega

theorem trans_S_black_r6 {a L : Int} (ha : a % 10 = 6) (ha10 : 10 < a) (hs : isS_r6 a L)
    (hleg : L + a ≤ H0 a) :
    isE_r6 a ((L + a)) ∧ phi5 a ((L + a)) .east = addPoint (phi5 a L .south) (1, 0) := by
  have hH : H0 a = 2 * a + 3 := by simp [H0, ha]
  rcases hs with ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩ | ⟨h10, hlo, hhi⟩
  · 
    exfalso
    have hgt : H0 a < (L + a) := by rw [hH]; omega
    omega
  · 
    constructor
    · left
      have h10t : (L + a) % 10 = 1 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 0 := by omega
      have hls : L ≤ a - 1 := by omega
      have hXs : X5 a L = -5 := X5_r6_of0_low a L ha h5s hls
      have h5t : (L + a) % 5 = 1 := by omega
      have hXt : X5 a (L + a) = -4 := X5_r6_of1 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; left
      have h10t : (L + a) % 10 = 2 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 1 := by omega
      have hXs : X5 a L = -4 := X5_r6_of1 a L ha h5s
      have h5t : (L + a) % 5 = 2 := by omega
      have hXt : X5 a (L + a) = -3 := X5_r6_of2 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; left
      have h10t : (L + a) % 10 = 3 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 2 := by omega
      have hXs : X5 a L = -3 := X5_r6_of2 a L ha h5s
      have h5t : (L + a) % 5 = 3 := by omega
      have hXt : X5 a (L + a) = -2 := X5_r6_of3 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; left
      have h10t : (L + a) % 10 = 4 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 3 := by omega
      have hXs : X5 a L = -2 := X5_r6_of3 a L ha h5s
      have h5t : (L + a) % 5 = 4 := by omega
      have hXt : X5 a (L + a) = -1 := X5_r6_of4 a (L + a) ha h5t
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega
  · 
    constructor
    · right; right; right; right
      have h10t : (L + a) % 10 = 5 := by omega
      exact ⟨h10t, by omega, by omega⟩
    · have h5s : L % 5 = 4 := by omega
      have hXs : X5 a L = -1 := X5_r6_of4 a L ha h5s
      have h5t : (L + a) % 5 = 0 := by omega
      have hlt : a ≤ (L + a) := by omega
      have hXt : X5 a (L + a) = 0 := X5_r6_of0_high a (L + a) ha h5t hlt
      have hX : X5 a (L + a) = X5 a L + 1 := by rw [hXt, hXs]; omega
      apply Prod.ext
      · simp [phi5, addPoint, hX]
      · simp [phi5, addPoint]
        have hy' := Y5_mul5_r6 a (L + a) ha
        have hy := Y5_mul5_r6 a L ha
        rw [hXt] at hy'
        rw [hXs] at hy
        rw [hH] at hy' hy
        have hk : 5 * (Y5 a (L + a) - (Y5 a L + 0)) = 0 := by omega
        have hz : Y5 a (L + a) - (Y5 a L + 0) = 0 := by omega
        omega

/-! ## Closure and recurrence for `r = 1` -/

theorem closure_r1 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 1) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r1 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r1 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r1 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r1 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r1 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r1 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r1 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r1 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r1 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 1) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r1 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r1 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r1 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r1 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r1 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r1 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r1 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r1 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r1 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 2` -/

theorem closure_r2 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 2) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r2 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r2 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r2 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r2 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r2 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r2 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r2 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r2 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r2 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 2) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r2 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r2 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r2 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r2 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r2 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r2 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r2 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r2 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r2 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 3` -/

theorem closure_r3 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 3) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r3 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r3 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r3 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r3 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r3 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r3 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r3 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r3 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r3 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 3) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r3 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r3 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r3 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r3 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r3 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r3 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r3 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r3 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r3 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 4` -/

theorem closure_r4 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 4) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r4 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r4 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r4 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r4 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r4 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r4 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r4 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r4 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r4 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 4) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r4 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r4 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r4 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r4 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r4 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r4 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r4 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r4 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r4 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

/-! ## Closure and recurrence for `r = 6` -/

theorem closure_r6 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 6) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    S38 a (succPQ a 5 s c) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r6 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_E_black_r6 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | north =>
      have hsN : isN_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r6 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_N_black_r6 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | west =>
      have hsW : isW_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r6 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_W_black_r6 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
  | south =>
      have hsS : isS_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r6 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1
      | true =>
          have h := trans_S_black_r6 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          simpa [S38, ha] using h.1

theorem recurrence_r6 {a : Int} {s : Int × Direction} {c : Bool}
    (ha : a % 10 = 6) (ha10 : 10 < a) (hs : S38 a s)
    (hleg : 0 ≤ (succPQ a 5 s c).1 ∧ (succPQ a 5 s c).1 ≤ H0 a) :
    phi5 a (succPQ a 5 s c).1 (succPQ a 5 s c).2 =
      addPoint (phi5 a s.1 s.2) (u38 (turn c s.2)) := by
  rcases s with ⟨L, d⟩
  cases d with
  | east =>
      have hsE : isE_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_E_white_r6 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .east) false = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_E_black_r6 ha ha10 hsE (by have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .east) true = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
  | north =>
      have hsN : isN_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_N_white_r6 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .north) false = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_N_black_r6 ha ha10 hsN (by have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .north) true = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
  | west =>
      have hsW : isW_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_W_white_r6 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .west) false = ((L + 5), .north) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_W_black_r6 ha ha10 hsW (by have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .west) true = ((L - 5), .south) := rfl
          rw [hsuc]
          exact h.2
  | south =>
      have hsS : isS_r6 a L := by simpa [S38, ha] using hs
      cases c with
      | false =>
          have h := trans_S_white_r6 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl; simpa [hsuc] using hleg.1)
          have hsuc : succPQ a 5 (L, .south) false = ((L - a), .west) := rfl
          rw [hsuc]
          exact h.2
      | true =>
          have h := trans_S_black_r6 ha ha10 hsS (by have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl; simpa [hsuc] using hleg.2)
          have hsuc : succPQ a 5 (L, .south) true = ((L + a), .east) := rfl
          rw [hsuc]
          exact h.2

end Structural38Q5
end LangtonsAnt


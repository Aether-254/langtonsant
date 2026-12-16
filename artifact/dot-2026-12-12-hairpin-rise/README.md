# Exact clocks at separation nine beyond a finite set of core lengths

Work in `LangtonsAnt.Bilateral.Hairpin.Rise`. As in
`HairpinPlacement`, the two outward standard tails start at
`reverseC s` and `run s T` with a common direction q and ordered
absolute lower levels L,R. Write D = |R−L|. For D=9 their two
eleven-level strips overlap on two levels.

Let A,B be the two **least** positive-period pose clocks starting
from s and from `returning s T = reverseC (run s T)`, respectively.
Reversal toggles the head square. T is the ordinary bridge length;
the length after trimming is t = A+B−T. Neither clock means the
first occurrence of the canonical phase.

## Joint criterion

At D=9, outside the explicit list of t values

    6, 7, 9, 10, 11, 12, 13, 15, 17, 19,

the exact finite-board existence criterion is

    A ≤ T,    B ≤ T,    T+5 ≤ A+B.

See `nine`. In particular `nine_eventual` covers **every** case
T+20 ≤ A+B. `finite` and `arbitrary` combine this statement with the
disjoint case for all D ≥ 9, with the same exceptions only at D=9.
The criterion there is `Price`: D odd, A,B ≤ T and T+m ≤ A+B,
where m = 5 at D=9 and m = D−8 otherwise. Any ordered placement and
quarter-turn q are allowed.

The ten listed t values are **not excluded by the theorem**: they
are deliberately left undecided. The necessary inequalities still
apply to them. Nothing below D=9 is classified here.

## Why this is more than padding

Before any padding, `base14`, `base16`, `base21`, `base23` give
actual finite witnesses at L=−9, R=0, q=west, with A=B=t, on

    14+4k,    16+4k,    21+4k,    23+4k        (k ≥ 0).

These are first terms of the **proved progressions**, not assertions
of minimality in the respective residue classes. `base5` and
`base8` give individual additional cores. The 21+4k family is from
`HairpinPump` and the length-five witness from `HairpinMargin`.

The other progressions replace two internal turns by a route up
two columns and back. `Rung.travel` verifies 2+4k moves including
the repeated sites and their toggles. `Cut.insert` transports the
two comparisons needed for least onset and preserves all board data
outside the marked half-columns. `screen_safe` checks the complete
infinite rays using their first positions, not just one period.
The kernel verifies four explicit finite seeds, their endpoint
masks, and the three column clearances. No completeness assumption
about those seeds or phases is used. Only after exact unpadded
clocks are proved are placement and padding applied.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinMargin`, `HairpinPump` and their dependencies. Both local
modules are rebuilt and all 51 theorem axiom reports compared exactly.

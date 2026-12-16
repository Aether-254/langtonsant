# Sharp one-sided clocks at absolute separation at least nine

Work in `LangtonsAnt.Bilateral.Hairpin.Margin`. Fix a quarter-turn
q and arbitrary ordered absolute lower levels L and R, in the same
inverse-q coordinate y−x used in hairpin-placement. Put

    D = |R−L| ≥ 9,    m = 5 if D = 9, otherwise m = D−8.

The ordinary bridge has T steps. The least positive-period pose
translation clocks A and B start at s and `reverseC (run s T)`,
respectively; reversal toggles the head square. Neither clock is
the first occurrence of a particular labelled phase.

* `lengths` and `finite_lengths`: existence is equivalent to
  D odd and T ≥ m, on arbitrary or finite-support boards.
* `left_projection` and `right_projection`: each clock considered
  separately has exactly the integer range [m,T] when D is odd.
  `left_edge` and `right_edge` provide finite witnesses for every
  permitted value.
* `price`: even arbitrary initial boards require A,B ≤ T and
  A+B ≥ T+m. Every allowed pair on the lower boundary A+B=T+m
  occurs on a finite board (`frontier`).
  `minimum_iff` says that for each allowed fixed A the minimum
  partner is B = T+m−A, attained by a finite board and sharp
  against all boards. The analogous assertion follows in the
  other direction from `right_edge` and `price`.

For D=9 this is **not** a classification of the interior
A+B > T+5. For D≥11, the full joint criterion is available in
hairpin-placement. No claims below D=9 are needed.

All witnesses here use the previously verified cores plus
orientation and clock padding. There is no new enumeration.
Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`HairpinNarrow`, `HairpinPlacement` and dependencies. Both modules
are rebuilt and the 11 theorem axiom reports compared exactly.

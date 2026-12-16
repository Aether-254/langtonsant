# An immediate finite witness for each realizable odd train

Run `bash check.sh "$LEAN_PATH"` under Lean 4.36.0 with **FringeOrigin**
and its transitive imports. This checks two new symbolic modules and their
axiom reports, without running a concrete case.

Namespace `LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe`.
Let m > 0, q = 2m+1, C′ = floor((m+1)/2) · 2^((m−1)m/2).

`immediate_iff` states that the existence of a perpetual exact q-train
on *some* legitimate view, after an arbitrary past, is equivalent to
existence of a compressed letter a with the following properties:

* `harvest m a` is a finite state with at most m(m+1)/2 black-list entries.
  Its head is at (0,m−2i) facing east. The new [−m,0] × [0,m] box contains
  its ink. The letter chooses 0 ≤ i < floor((m+1)/2) and an interior word
  of (m−1)m/2 bits. The outer stored diagonal is filled black.
* **Physical translation from state time zero**:
  `HighwayFrom (harvest m a).toState 0 (q*(2*k)) (k,−k)`
  for some 1 ≤ k ≤ C′. This is not asserted to be a primitive period.
* The box records precisely the departures j with (j+1) mod q = 0. Thus
  the **first marked departure is q−1**, not zero. The silence before
  that mark is a property of this new witness, not an assumption about
  the past of the original orbit.

The proof cuts at a repeating eastern arrival, then carries the entire
pose trace into its compressed image with regenerated outside-white
walls. Immediate translation is asserted on this re-seeded orbit, not
at the original observer's start. This is a uniform existence equivalence,
not an assertion of existence for any specific spacing.

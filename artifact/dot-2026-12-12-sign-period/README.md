# Finite changes of the observation reference preserve eventual periods

Import `SignTraceTransfer`, namespace `LangtonsAnt.SignTrace`.
Lean 4.36.0; the only external import is `LangtonsAnt`.
Use `bash check.sh "$LEAN_PATH"` with absolute compiled paths.
The script checks all four modules in a fresh directory and
compares the axiom audit. Verify with `sha256sum -c SHA256SUMS.txt`.

At query i define f_R(i) as the current read color XOR the value of
a **fixed reference** R at the current head position. R may be any
coloring; the physical initial board may also be arbitrary and
independent of R. This is a disagreement **stream**, not a claim
that an infinite board has finite Hamming distance from R.

## Periodic suffixes cannot keep returning

If f_R repeats every P>0 steps from T onward, every finite list X
contains the queried head position at **at most 2P·|X| times** in
the entire suffix [T,∞). `contacts` gives a list covering exactly
those times, including T if applicable. Repeated entries of X may
weaken the bound. The list can be empty.

* Each observed bit plus the fixed R and current absolute pose
  determines the next pose. Equal phase and equal pose would
  therefore give identical infinite pose continuations
  (`phases`, `follow`), even without equality of the evolving
  boards. Distinct such times would confine the head to a finite
  set, contradicting `escapes_finite_set` (`trapped`).
* At the same site on one orbit, the heading axis is fixed by
  `same_cell_same_axis`. Hence the site, direction sign and phase
  modulo P already identify the time uniquely (`injective`).
  The count uses 2P tickets per site. It bounds the number of
  visits, **not** a deadline on the last visit.

## Change of reference

Suppose Q(p)=R(p) XOR c off a finite list X, with constant c.
Then if f_R is periodic after T with P>0, f_Q agrees with f_R XOR c
except at at most 2P·|X| suffix indices (`exceptions`). The streams
agree up to that complement from some U≥T and f_Q has the same
period there (`transfer`). For X empty they already agree up to
that complement everywhere. The converse uses the same condition.

Thus `same_period` gives the identical set of eventual periods,
and `least` preserves the least positive period when it exists.
`finite` specializes to finite-support R versus the read stream.
P=0 is allowed only as a tautological period in the equivalences;
the contact and departure conclusions require P>0. No periodicity
of either stream is asserted unconditionally.

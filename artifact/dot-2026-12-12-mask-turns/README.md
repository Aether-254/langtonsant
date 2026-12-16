# Acceptance, phase transport and paired cycles for odd masks

Entry point `import TurnPair`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns`.
Use `bash check.sh PATH` with **RunStream** and dependencies.
Symbolic verification only. No graph instance is searched.

Let m be a **primitive** mask, q=|m|, L=2·half q and z an accepted
compressed vertex with first return k. Put P=Lk. Acceptance includes
the separate terminal record check. The label w at z is the literal
ordered primitive read root taken at the verified record onset.

## One circuit, one phase step

`around`, `edge`, `carry` and `walk_label` show that every vertex on
the cycle is accepted with the same first return k, and that i edges
advance its label by exactly iL, not just some unspecified cyclic shift.
Conversely the accepted vertex with that label is exactly the i-edge
destination. The proof reuses the genuine shifted joint observation and
the canonical key of the successor: it does not assume that resetting
the tight initial rectangle preserves all its early records.

`sized` proves the cycle contains exactly k distinct vertices, indexed
modulo k. This invariance concerns successful labels with primitive m.
It does not assert that a raw graph loop is accepted.

## Which cycles realize the rotations preserving this mask?

`Family m z k y` says y is accepted at k with a read word obtained by
shifting w by a multiple of q. Other unrelated words of the same length
need not be in the family. The mask is preserved literally because these
shifts are full turns of m.

* Even q: L=q. One k-cycle is the entire family (`even`).
* Odd q: L=2q. There is a unique companion u obtained by shifting w by q.
  The q-shift takes one of two disjoint k-cycles to the other. It
  commutes with motion along the cycles (`matched`), and doing it twice
  gives exactly the one-edge successor (`double`). It is not claimed to
  be an involution on individual vertices.
* `phase_same` uses minimality at P to prove equality of two literal
  read rotations iff their offsets agree modulo P. In particular P is
  even here. An odd q plus an even stride multiple and a plain even
  stride multiple can never yield the same label (`disjoint`).
* `halves` and `odd_pair` prove that these two cycles exhaust precisely
  the stated family. `odd_phases` gives all 2k positions x(i), labels
  shifted by qi, equal vertices iff i≡j mod 2k, and successor x(i+2).
  The quantifiers cover repeated positive turns as well as the first
  2k positions.

For an arbitrary input spelling l, apply these results to m=shrink l
when l is nonempty. Its primitive length, not the size of a repeated
spelling, determines the parity case.
